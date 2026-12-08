-- Prove2me | Theorems.hex_8a.hex_ed.Thm_XiaoAffineDiag_per_sample_cost
-- name    : XiaoAffineDiag.per_sample_cost
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:06.83928+00:00
-- url     : https://prove2.me/theorems/8aedb991-410c-5511-aaec-369e764c4835
-- title:
--   Per-sample cost $O(n^3T)$ after $O((m+nT)n^2T+mn^3)$ preprocessing, with no dependence on the number of logical qubits
-- statement:
--   There are fixed word-RAM programs: a preprocessing program and a per-sample program for each of three pipelines. For every constant $c$ there is a constant $K$ such that the following holds for every layered $\mathcal{AD}^{(3)}$ instance satisfying the Section S4.3 assumptions with constant $c$ (at most $cn$ gates per layer, gates on at most $c$ qubits, $m\le cnT$ checks, light cones of at most $c$ consecutive fault positions):
--   - the preprocessing run, on the instance and the light-cone intervals, halts within $K\big((m+nT)n^2T+mn^3\big)$;
--   - from every memory it can leave, one run of the per-sample program, which is one complete Monte Carlo trajectory (drawing the faults, one exact syndrome sample, and the evaluation), halts within $Kn^3T$.
--
--   Both bounds are written with $n+1$, $T+1$ in place of $n$, $T$. Oracle calls to the noise sampler, the decoder and the postselection rule cost only their input and output length. The three pipelines are:
--   1. (fidelity) the output has expectation exactly $F_{\rm out}$ of Theorem 6;
--   2. (observables) the output, multiplied by $e^{i\phi}$, has expectation exactly $\langle O\rangle_{\rm out}$ of Theorem 7 for $O=e^{i\phi}o\in\mathcal{XD}^{(2)}_n$;
--   3. (syndrome) the program outputs a fault configuration $e$ and a syndrome $\mathbf s$ with law exactly $p_e\Pr(\mathbf s|e)$.
--
--   There is no dependence on the number of encoded qubits beyond $n$ and $T$.
--
--   Differences from the source:
--   - encoding: $O(n^3T)$ per sample and $C_{\rm pre}=O[(m+nT)n^2T+mn^3]$ → $K(n+1)^3(T+1)$ and $K\big((m+(n+1)(T+1))(n+1)^2(T+1)+m(n+1)^3\big)$, with $K$ depending only on the constant $c$ of the assumptions; reason: the same order for $n,T\ge1$; the shift keeps the bounds positive at the boundary
--   - encoding: unit-cost operations on bits and small-ring entries → the word RAM of the module `RAM` with word length $\lfloor\log_2(L+1)\rfloor+1$; values of $O(\log L)$ bits cost $O(1)$, longer values pay for their length; reason: this is the word RAM the operation counts of Section S4.3 assume; manipulating a $2^n$-dimensional vector is never one step
--   - encoding: the assumptions of Section S4.3 (O(n) gate locations per layer, constant-support gates, m = O(nT), local backward light cones) → `IsLocalInstance c` with the light-cone intervals given with the instance; reason: the constants of the $O(\cdot)$ assumptions are one constant $c$, fixed before the instance; the detector structure is part of the circuit's design
--   - generalization: local circuit-level noise, sampled location by location at cost $O(nT)$ → any law of fault configurations, given by a sampler oracle returning a whole configuration (a call costs its $(T+1)(2n+1)$ output entries); reason: a configuration has at most $2n(T+1)$ single-qubit components, which is all the $O(w_an^2)$ composition bound uses; a local noise law is a special case
--   - generalization: Pauli recovery $P_{\mathbf s}\Pi_{\mathbf s}=\Pi_0P_{\mathbf s}$ for every $\mathbf s$ → required only on nonempty syndrome sectors; reason: empty sectors (dependent checks) never occur and contribute $0$; for independent checks the conditions coincide
--   - encoding: decoder and postselection runtime excluded → decoder and postselection rule are oracles; a call costs its query and answer lengths; reason: their own work is not counted
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, p. 2; Section S4.3, Eqs. (S40)-(S50), SM pp. 9-10 (PDF pp. 16-17)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
import Definitions.hex_5a.hex_f9.Def_XiaoAffineDiag_fOut
import Definitions.hex_71.hex_bd.Def_XiaoAffineDiag_IsLocalInstance

open Matrix

namespace XiaoAffineDiag

/-- **Per-sample cost `O(n³T)` after preprocessing** (arXiv:2610.03605v1, p. 2; Section S4.3,
Eqs. (S43), (S49)–(S50), SM pp. 9–10, PDF pp. 16–17). There are fixed word-RAM programs — a
preprocessing program and a per-sample program for each of three pipelines — such that for every
constant `c` there is a constant `K` with the following property. For every layered `AD(3)`
instance satisfying the Section S4.3 assumptions with constant `c` (at most `c·n` gates per
layer, gates on at most `c` qubits, `m ≤ c·n·T` checks, light cones of at most `c` consecutive
fault positions), the preprocessing run, on the instance and the light-cone intervals, halts
within `K · ((m + nT) n² T + m n³)` steps, and from every memory it can leave, one run of the
per-sample program (one complete Monte Carlo trajectory: drawing the faults, one exact syndrome
sample, and the evaluation) halts within `K · n³ T` steps (with `n + 1`, `T + 1` in place of `n`,
`T`), oracle calls to the noise sampler, the decoder and the postselection rule costing only their
input and output length, and

1. (fidelity) its output has expectation exactly `F_out` of Theorem 6;
2. (observables) its output, times `e^{iϕ}`, has expectation exactly `⟨O⟩_out` of Theorem 7 for
   `O = e^{iϕ}·o ∈ XD(2)_n`;
3. (syndrome) it outputs a fault configuration `e` and a syndrome `s` with law exactly
   `p_e · Pr(s|e)`.

There is no dependence on the number of encoded qubits beyond `n` and `T`. -/
theorem per_sample_cost :
    ∃ (Pf Sf Po So Ps Ss : Program), ∀ c : ℕ, ∃ K : ℕ,
    (∀ (n m : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (ψ : Vec n) (M : Fin m → PauliString n)
        (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool)
        (t₀ t₁ : Fin m → ℕ),
        C.IsAD 3 → IsStabState S ψ → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C ψ = idealOut C ψ) →
        IsRecovery M dec → IsLocalInstance c C M t₀ t₁ →
        RunsWithin (fidOracles p dec acc) Pf (initConfig (fidInput C S M ++ encIntervals t₀ t₁))
            (K * preBound n m C.length) ∧
        ∀ cfg ∈ (runSteps (fidOracles p dec acc) Pf
            (initConfig (fidInput C S M ++ encIntervals t₀ t₁)) (K * preBound n m C.length)).support,
          RunsWithin (fidOracles p dec acc) Sf (restart cfg) (K * sampleBound n C.length) ∧
          (outLaw (fidOracles p dec acc) Sf (restart cfg)
              (K * sampleBound n C.length)).support.Finite ∧
          expectOut (outLaw (fidOracles p dec acc) Sf (restart cfg) (K * sampleBound n C.length))
              decValue = (fOut C p ψ M dec acc : ℂ)) ∧
    (∀ (n m k : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (Ω : Vec n) (G : Fin k → PauliString n)
        (M : Fin m → PauliString n) (Q : (Fin m → ZMod 2) → PauliString n)
        (O : UG n) (ϕ : ℝ) (o : XD2Form n) (t₀ t₁ : Fin m → ℕ),
        C.IsAD 3 → IsStabState S Ω → IsCommutingHermitian G → IsCommutingHermitian M →
        circuitMat C * refProj G * (circuitMat C)ᴴ = syndProj M 0 →
        refProj G *ᵥ Ω = Ω → IsCorrection M Q →
        O ∈ xdLevel n 2 → (O : Op n) = Complex.exp (ϕ * Complex.I) • o.mat →
        IsLocalInstance c C M t₀ t₁ →
        RunsWithin (obsOracles p Q) Po (initConfig (obsInput C S G M o ++ encIntervals t₀ t₁))
            (K * preBound n m C.length) ∧
        ∀ cfg ∈ (runSteps (obsOracles p Q) Po
            (initConfig (obsInput C S G M o ++ encIntervals t₀ t₁))
            (K * preBound n m C.length)).support,
          RunsWithin (obsOracles p Q) So (restart cfg) (K * sampleBound n C.length) ∧
          (outLaw (obsOracles p Q) So (restart cfg) (K * sampleBound n C.length)).support.Finite ∧
          Complex.exp (ϕ * Complex.I) *
              expectOut (outLaw (obsOracles p Q) So (restart cfg) (K * sampleBound n C.length))
                decValue =
            correctedObs C p Ω M Q (O : Op n)) ∧
    (∀ (n m : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (Ω : Vec n) (M : Fin m → PauliString n) (t₀ t₁ : Fin m → ℕ),
        C.IsAD 3 → IsStabState S Ω → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C Ω = idealOut C Ω) →
        IsLocalInstance c C M t₀ t₁ →
        RunsWithin (noiseOracles p) Ps (initConfig (fidInput C S M ++ encIntervals t₀ t₁))
            (K * preBound n m C.length) ∧
        ∀ cfg ∈ (runSteps (noiseOracles p) Ps
            (initConfig (fidInput C S M ++ encIntervals t₀ t₁)) (K * preBound n m C.length)).support,
          RunsWithin (noiseOracles p) Ss (restart cfg) (K * sampleBound n C.length) ∧
          ∀ (e : FaultConfig n C.length) (s : Fin m → ZMod 2),
            outLaw (noiseOracles p) Ss (restart cfg) (K * sampleBound n C.length)
                (encFault e ++ encBits s) =
              p e * ENNReal.ofReal (syndProb C e Ω M s)) := by sorry

end XiaoAffineDiag
