-- Prove2me | Theorems.hex_4f.hex_78.Thm_QDriftConc_corollary_3_2
-- name    : QDriftConc.corollary_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:16.40494+00:00
-- url     : https://prove2.me/theorems/4f78f52f-d610-5867-b1d2-5f63a5bc3d6a
-- title:
--   Corollary 3.2 (corrected: the bias term $\sum_k\beta_k$ is added) — randomized compiling without mixing
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $n,N\ge1$, $U_1,\dots,U_N$ fixed unitaries and $V_1,\dots,V_N$ random unitaries on $n$ qubits, $\eta\ge0$ and $\beta_k\ge0$ with, almost surely,
--   $$\|U_k-V_k\|\le\eta,\qquad\|\mathbb E_{k-1}V_k-U_k\|\le\beta_k,\qquad \mathbb E_{k-1}V_k=\mathbb E[V_k\mid V_{k-1},\dots,V_1].$$
--   With $U=U_N\cdots U_1$ and $V=V_N\cdots V_1$:
--   $$\mathbb E\|U-V\|\le C\sqrt{nN}\,\eta+\sum_k\beta_k,\qquad \mathbb E\|(U-V)\psi\|\le C\sqrt N\,\eta+\sum_k\beta_k\ \text{ for every unit vector }\psi .$$
--   ($\beta_k=\eta$ is always admissible.)
--
--   Differences from the source:
--   - correction: E‖U − V‖ ≲ √(nN) η (and √N η for a fixed input) → the bounds C√(nN)η + Σ_k β_k and C√N η + Σ_k β_k with ‖E_{k−1}V_k − U_k‖ ≤ β_k; reason: the paper derives the corollary from Theorem 3, whose bound carries the bias 2Σb_k; counterexample to the printed form: n = 1, U_k = I, V_k = diag(1, e^{iθ}) deterministic, N = ⌈π/θ⌉: η ≈ θ, ‖U − V‖ ≈ 2 while √N η ≈ π/√N → 0; excluded: nothing (β_k = η always works)
--   - reading: 'the √n factor disappears if we restrict attention to a fixed input state' → E‖(U − V)ψ‖ ≤ C√N η + Σβ_k for every unit ψ; reason: the operator-norm error on one input vector
--   - reading: ≲ / Ω(·) / 'a (modest) numerical constant' suppress absolute constants → ∃ C > 0 quantified before n, the Hamiltonian, t, ε, δ, N; reason: one absolute constant, independent of every parameter
--   - encoding: E‖·‖ of a random norm → lower Lebesgue integral of ENNReal.ofReal ‖·‖; reason: the norm is bounded and nonnegative; avoids the Bochner default for non-integrable functions
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Corollary 3.2 (p. 7)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Corollary 3.2** (randomized compiling without mixing, p. 7; corrected: the bias term
`Σ_k β_k` is added). There is an absolute constant `C > 0` such that: if fixed unitaries `U_k`
and random unitaries `V_k` on `n` qubits (`k = 1, …, N`) obey `‖U_k − V_k‖ ≤ η` and
`‖E_{k−1}V_k − U_k‖ ≤ β_k` almost surely (`E_{k−1} = E[· | V_{k−1}, …, V_1]`), then with
`U = U_N ⋯ U_1`, `V = V_N ⋯ V_1`:
`E‖U − V‖ ≤ C √(nN) η + Σ_k β_k`, and `E‖(U − V)|ψ⟩‖ ≤ C √N η + Σ_k β_k` for every unit
vector `ψ`. -/
theorem corollary_3_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (N : ℕ), 1 ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : Fin N → Op (2 ^ n)) (V : Fin N → Ω → Op (2 ^ n)),
        (∀ k, IsUnitary (U k)) → (∀ k, Measurable (V k)) → (∀ k ω, IsUnitary (V k ω)) →
        ∀ (η : ℝ) (β : Fin N → ℝ), 0 ≤ η → (∀ k, 0 ≤ β k) →
        (∀ k, ∀ᵐ ω ∂μ, opNorm (U k - V k ω) ≤ η) →
        (∀ k, ∀ᵐ ω ∂μ, opNorm (condExpPast μ V k ω - U k) ≤ β k) →
        (∫⁻ ω, ENNReal.ofReal (opNorm (prodRev U - prodRev fun k => V k ω)) ∂μ ≤
            ENNReal.ofReal (C * Real.sqrt (n * N) * η + ∑ k, β k)) ∧
        ∀ ψ : Fin (2 ^ n) → ℂ, IsUnitVec ψ →
          ∫⁻ ω, ENNReal.ofReal (vnorm ((prodRev U - prodRev fun k => V k ω) *ᵥ ψ)) ∂μ ≤
            ENNReal.ofReal (C * Real.sqrt N * η + ∑ k, β k) := by sorry

end QDriftConc
