-- Prove2me | Theorems.hex_6b.hex_e6.Thm_MatDiffQ_theorem_16
-- name    : MatDiffQ.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:32.87647+00:00
-- url     : https://prove2.me/theorems/6be61109-c114-5007-895f-48720dbe8394
-- title:
--   Theorem 16 — time-dependent linear-systems history-state preparation
-- statement:
--   There are universal $C_0$ and $p_*>0$ such that for all $n,\mathrm{nanc}$, $a>0$, $t>0$, $M=\lceil ta\rceil$, $R\ge1$, $\epsilon_{\rm hist}>0$ and known $L_1,W_0,W,\Gamma\ge0$, with $\hat\kappa=aL_1+RW_0$, there are a time grid $J=2^r$ and a circuit such that for every $C^1$ coefficient $A$ with $\|A(s)\|\le a$, $\|A'(s)\|\le\Gamma$ on $[0,t]$, transition matrix $W_A$ with $\|W_A\|_{L1}\le L_1$, $\|W_A(s,0)\|\le W_0$, $\|W_A(s',s)\|\le W$ ($s\le s'$), every exact block-encoding $U_A$ of $\sum_j|j\rangle\langle j|\otimes A(\tau_j)/a$ and every $U_\phi|0\rangle=\phi$, for some $p_A\in[p_*,1]$ the output is within $\epsilon_{\rm hist}$ of $\sqrt{p_A}|0\rangle_a|\tilde\phi_{\rm hist}\rangle+|0^\perp\rangle$ (B15)/(B17); it makes at most $C_0\hat\kappa\ell(1/\epsilon_{\rm hist})$ queries to $U_\phi$ and inverse, at most $C_0\hat\kappa\ell(1/\epsilon_{\rm hist})\ell((at+R)W/\epsilon_{\rm hist})$ to $U_A$ and inverse, and at most $C_0\hat\kappa\ell(1/\epsilon_{\rm hist})\ell((at+R)W/\epsilon_{\rm hist})(\ell(t\Gamma/(a\epsilon_{\rm hist}))+\ell((at+R)W/\epsilon_{\rm hist}))(1+\mathrm{nanc})$ additional gates.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: ‖W_A‖_{L1}, max_s‖W_A(s,0)‖, max_{s≤s′}‖W_A(s′,s)‖, max_s‖A′(s)‖ of the hidden matrices in the bound → a known upper bound passed to the circuit, assumed for every instance; reason: R12: the circuit is chosen before A; the paper does the same for ξ_Y and L̃; exact when the bound is attained
--   - reading: 'p₀ > 0 is a constant' (p_A, p_B) → p₀ ≥ p_* for a universal p_* > 0, p₀ ≤ 1, chosen after the instance; reason: R6
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: a time register of J grid points, J polynomial in t, 1/ϵ and the derivative bound → J = 2^r with r chosen by the circuit (existential before the instance), τ_j = j t / J; reason: R9: the grid is part of the algorithm
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - generalization: a ≥ ‖A(t)‖ > 0 → ‖A(s)‖ ≤ a on [0,t] with a > 0; A = 0 allowed; reason: the construction does not use ‖A‖ > 0
--   - encoding: A′(s) appears in the bounds (A differentiable on [0,t]) → A is C¹ on [0,t] (entrywise), with derivative bound Γ (`TDCoeff`); reason: the standing assumption of Appendix B, p. 29
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - encoding: U|0⟩_a|0⟩_clock|0⟩_hist ≈ (target) + |0⊥⟩, with |0⊥⟩ orthogonal to |0⟩_a → the component of U|0⟩ on which all flag/work wires are 0 is within ϵ of the target (`PrepWithin`); reason: the best |0⊥⟩ is the flag-≠0 component of U|0⟩, so the two conditions are equivalent
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 16, p. 31

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 16** (Complexity of history state preparation via the linear systems approach
(time-dependent); arXiv:2605.16195v1, p. 31). There are universal constants `C₀` and `p_* > 0`
such that: for `a > 0`, `t > 0`, `M = ⌈ta⌉`, `R ≥ 1`, `ϵ_hist > 0` and known bounds
`L₁ ≥ ‖W_A‖_{L1}` (B31), `W₀ ≥ max_{s∈[0,t]} ‖W_A(s,0)‖`, `W ≥ max_{s≤s′} ‖W_A(s′,s)‖`,
`Γ ≥ max_s ‖A′(s)‖`, there is a circuit, with a time grid `J = 2^r` of its choice, that for
every `C¹` coefficient `A` with `max_s ‖A(s)‖ ≤ a` meeting the bounds, every block-encoding
`U_A` of `∑_{j<J} |j⟩⟨j| ⊗ A(τ_j)/a` and every `U_ϕ` preparing `ϕ`, implements (B17),
`U|0⟩_a|0⟩_clock|0⟩ ≈ √p_A |0⟩_a |ϕ̃_hist⟩ + |0⊥⟩` with `p_A ≥ p_*` and the reverse-order history
state (B15), within `ϵ_hist` in Euclidean distance, using `O(κ̂ log(1/ϵ_hist))` queries to `U_ϕ`
and its inverse, `O(κ̂ log(1/ϵ_hist) log((at+R) W/ϵ_hist))` queries to `U_A` and its inverse,
and `O(κ̂ log(1/ϵ_hist) log((at+R)W/ϵ_hist)(log(tΓ/(aϵ_hist)) + log((at+R)W/ϵ_hist)))`
additional gates, `κ̂ = a L₁ + R W₀` (`log = ℓ`; gate count with the factor `1 + nanc`). -/
theorem theorem_16 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ pstar : ℝ, 0 < pstar ∧
      ∀ (n nanc : ℕ) (a t : ℝ) (R : ℕ) (ε L₁ W₀ W Γ : ℝ),
        0 < a → 0 < t → 1 ≤ R → 0 < ε → 0 ≤ Γ →
        let κh := a * L₁ + R * W₀
        ∃ (r f : ℕ) (gs : List (Gate Orc (widthT n r nanc)
            ((n + Nat.clog 2 (⌈t * a⌉₊ + R)) + f))),
          queries gs .B = 0 ∧ queries gs .C = 0 ∧ queries gs .D = 0 ∧ queries gs .psi = 0 ∧
          (queries gs .phi : ℝ) ≤ C₀ * κh * ell (1 / ε) ∧
          (queries gs .A : ℝ) ≤ C₀ * κh * ell (1 / ε) * ell ((a * t + R) * W / ε) ∧
          (gateCount gs : ℝ) ≤
            C₀ * κh * ell (1 / ε) * ell ((a * t + R) * W / ε) *
              (ell (t * Γ / (a * ε)) + ell ((a * t + R) * W / ε)) * (1 + nanc) ∧
          ∀ (A : ℝ → Op n) (WA : ℝ → ℝ → Op n) (x : Bits n → ℂ)
            (O : ∀ j, Op (widthT n r nanc j)),
            TDCoeff A t a Γ → IsTransition A t WA → L1NormLE WA t L₁ →
            (∀ s ∈ Set.Icc 0 t, specNorm (WA s 0) ≤ W₀) →
            (∀ s ∈ Set.Icc 0 t, ∀ s' ∈ Set.Icc 0 t, s ≤ s' → specNorm (WA s' s) ≤ W) →
            IsBlockEncoding (k := n + r) (a := nanc) a 0 (O .A) (timeDiag A t) →
            IsStatePrep (w := n) (O .phi) x →
            ∃ p : ℝ, pstar ≤ p ∧ p ≤ 1 ∧
              PrepWithin (runMat O gs)
                (fun q => (Real.sqrt (p / normHistT WA t ⌈t * a⌉₊ R x) : ℂ) *
                  histRev WA t ⌈t * a⌉₊ R x q) ε := by sorry

end MatDiffQ
