-- Prove2me | Theorems.hex_b3.hex_16.Thm_XiaoAffineDiag_theorem_6
-- name    : XiaoAffineDiag.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:44.080415+00:00
-- url     : https://prove2.me/theorems/b3163859-4c3f-58b5-a7a5-fbddc30932ac
-- title:
--   Theorem 6 — logical fidelity $F_{\rm out}$ has an unbiased Monte Carlo estimator with polynomial cost per attempted sample
-- statement:
--   There is one randomized word-RAM program $P$ and one polynomial bound $c\,N^k$ for which the following holds on every instance of the logical-fidelity setting. An instance consists of:
--   - $n$ qubits, comprising all data and ancilla qubits;
--   - a layered $\mathcal{AD}^{(3)}$ circuit $C$ with unitary $U$;
--   - an ideal stabilizer input $|\psi\rangle$ with tableau $S$;
--   - commuting Hermitian Pauli checks $M_1,\dots,M_m$ stabilizing $|\phi\rangle=U|\psi\rangle$ (virtual checks included, possibly incomplete);
--   - any Pauli decoder $\mathbf s\mapsto P_{\mathbf s}$ with $P_{\mathbf s}\Pi_{\mathbf s,\mathcal M}=\Pi_{0,\mathcal M}P_{\mathbf s}$ on every nonempty syndrome sector;
--   - any postselection rule $A\subseteq\mathbb Z_2^m$;
--   - any law $p$ of circuit-level Pauli fault configurations.
--
--   The program is given $(n,C,S,M)$ and oracle access to a sampler of $p$ (oracle 0), to the decoder (oracle 1) and to the rule $A$ (oracle 2). On every run, rejected samples included, it halts within $c\,(n+m+|C|+T+1)^k$, each oracle call costing only its input and output length. Its output is a value in $\mathbb Z[\zeta_8][1/2]$, with rejected samples outputting $0$. The output law has finite support and expectation exactly
--   $$F_{\rm out}=\sum_ep_e\sum_{\mathbf s\in A}\big|\langle\phi|P_{\mathbf s}\Pi^{\rm out}_{\mathbf s,\mathcal M}U_e|\psi\rangle\big|^2,$$
--   which is Eq. (7) when $A=\mathbb Z_2^m$ (no postselection).
--
--   Differences from the source:
--   - generalization: the assumptions of the logical-fidelity section: reference projectors $\Pi^{\rm in}_0$, $\Pi^{\rm out}_0$, Eq. (6), $\Pi^{\rm in}_0|\psi\rangle=|\psi\rangle$, $\mathcal M\le$ output stabilizer group → only that the checks stabilize $|\phi\rangle=U|\psi\rangle$; reason: F_out and the estimator use only this (the absorption step of (S37)); the paper's assumptions imply it
--   - generalization: Pauli recovery $P_{\mathbf s}\Pi_{\mathbf s,\mathcal M}=\Pi_{0,\mathcal M}P_{\mathbf s}$; S4.1 requires the virtual syndrome to be decoded independently → any Pauli decoder satisfying the relation on every nonempty syndrome sector; reason: empty sectors (dependent checks, e.g. a stabilizer measured twice) never occur and contribute $0$; the independence requirement only restricts which decoders are of interest
--   - reading: "recovered output fidelity" with postselection → the accepted, unnormalized $F_{\rm out}=\sum_ep_e\sum_{\mathbf s\in A}|\cdot|^2$, rejected samples output $0$; reason: postselection is handled by rejecting the branch (p. 3); with $A=\mathbb Z_2^m$ this is Eq. (7); the normalized ratio is not an unbiased-estimator target
--   - reading: a stabilizer input $|\psi\rangle$ → given to the estimator by its tableau $S$, with $\psi$ a unit vector fixed by $S$; reason: the proof computes $w_e(\mathbf s)$ "from the stabilizer tableaux of the two states" (SM p. 8)
--   - encoding: polynomial cost per attempted sample in $n$ and the circuit size, excluding decoding and postselection → every run of a fixed word-RAM program halts within $c\,(n+m+|C|+T+1)^k$; decoder and postselection rule are oracles whose calls cost their query and answer lengths; reason: the $m$ measured checks are part of the circuit's measurement record and must be read; the oracles' own work is not counted
--   - encoding: efficiently sampleable circuit-level Pauli noise → oracle 0 returns an encoded sample of the noise law $p$; reason: a sampler call is one oracle call
--   - encoding: "admits an unbiased Monte Carlo estimator" → the output law has finite support and expectation (sum of probability times decoded value) exactly $F_{\rm out}$; outputs in $\mathbb Z[\zeta_8][1/2]$; reason: finite support makes the expectation a finite sum with no junk value; the sample values $w_e(\mathbf s)/q_e(\mathbf s)$ are dyadic
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Theorem 6, SM p. 7 (PDF p. 14), proof SM p. 8 (PDF p. 15); setting p. 3, Eqs. (6)-(7)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
import Definitions.hex_5a.hex_f9.Def_XiaoAffineDiag_fOut

open Matrix

namespace XiaoAffineDiag

/-- **Theorem 6** (Logical fidelity estimation; arXiv:2610.03605v1, SM p. 7, PDF p. 14; setting of
p. 3, Eqs. (6)–(7)). There is one randomized word-RAM program `P` and one polynomial bound
`c · N^k` such that for every instance of the logical-fidelity setting — all data and ancilla
qubits forming `n` qubits; a layered `AD(3)` circuit `C` with unitary `U`; an ideal stabilizer
input `|ψ⟩` with tableau `S`; commuting Hermitian checks `M_1, …, M_m` (virtual checks included,
possibly incomplete) stabilizing `|ϕ⟩ = U|ψ⟩`; any decoder `s ↦ P_s` (Pauli) with
`P_s Π_{s,𝓜} = Π_{0,𝓜} P_s` on every nonempty syndrome sector; any postselection rule `A ⊆ ℤ₂^m`; any law `p` of circuit-level
Pauli fault configurations — the program, given `(n, C, S, M)` and oracle access to a sampler of
`p` (oracle 0), to the decoder (oracle 1) and to the rule `A` (oracle 2), halts on every run within
`c · (n + m + |C| + T + 1)^k` steps, each oracle call costing only its input and output length, and
its output (a value in `ℤ[ζ₈][1/2]`, rejected samples output `0`) has finite support and
expectation exactly
`F_out = Σ_e p_e Σ_{s∈A} |⟨ϕ|P_s Π_{s,𝓜} U_e|ψ⟩|²` (Eq. (7); `A = ℤ₂^m`: no postselection). -/
theorem theorem_6 :
    ∃ P : Program, ∃ c k : ℕ,
      ∀ (n m : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (ψ : Vec n) (M : Fin m → PauliString n)
        (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool),
        C.IsAD 3 → IsStabState S ψ → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C ψ = idealOut C ψ) →
        IsRecovery M dec →
        RunsWithin (fidOracles p dec acc) P (initConfig (fidInput C S M)) (c * instSize m C ^ k) ∧
        (outLaw (fidOracles p dec acc) P (initConfig (fidInput C S M))
            (c * instSize m C ^ k)).support.Finite ∧
        expectOut (outLaw (fidOracles p dec acc) P (initConfig (fidInput C S M))
            (c * instSize m C ^ k)) decValue = (fOut C p ψ M dec acc : ℂ) := by sorry

end XiaoAffineDiag
