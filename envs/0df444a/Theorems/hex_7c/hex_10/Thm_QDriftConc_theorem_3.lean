-- Prove2me | Theorems.hex_7c.hex_10.Thm_QDriftConc_theorem_3
-- name    : QDriftConc.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:20.887209+00:00
-- url     : https://prove2.me/theorems/7c10ad8c-c5e8-51bd-a044-b704d9be84cd
-- title:
--   Theorem 3 (corrected: worst case $2\sum_k(a_k+b_k)$, average case $4\sum_kb_k$) — concentration for products of random unitaries
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $n,N\ge1$, $U_1,\dots,U_N$ fixed unitaries and $V_1,\dots,V_N$ random unitaries on $n$ qubits, and $a_k,b_k\ge0$ with, almost surely,
--   $$\|V_k-\mathbb E_{k-1}V_k\|\le a_k,\qquad\|\mathbb E_{k-1}V_k-U_k\|\le b_k,\qquad\mathbb E_{k-1}V_k=\mathbb E[V_k\mid V_{k-1},\dots,V_1]\ \ (9).$$
--   Let $V=V_N\cdots V_1$, $U=U_N\cdots U_1$, $\mathcal V(X)=VXV^\dagger$, $\mathcal U(X)=UXU^\dagger$, $(\mathbb E\mathcal V)(X)=\mathbb E[VXV^\dagger]$. Then
--   1. (worst case) $\|\mathcal U-\mathcal V\|_\diamond\le2\sum_k(a_k+b_k)$ almost surely;
--   2. (typical case) $\mathbb E\|\mathcal U-\mathcal V\|_\diamond\le C\sqrt{n\sum_ka_k^2}+2\sum_kb_k$;
--   3. (fixed input) $\mathbb E\|\mathcal U(\rho)-\mathcal V(\rho)\|_1\le C\sqrt{\sum_ka_k^2}+2\sum_kb_k$ for every state $\rho$;
--   4. (average case) $\|\mathcal U-\mathbb E\mathcal V\|_\diamond\le4\sum_kb_k$.
--
--   Differences from the source:
--   - correction: worst case ‖𝒰 − 𝒱‖⋄ ≤ 2Σ_k a_k → ‖𝒰 − 𝒱‖⋄ ≤ 2Σ_k (a_k + b_k); reason: counterexample: N = n = 1, U_1 = Z, V_1 = I deterministic: a_1 = η > 0 is admissible, b_1 = 2, ‖𝒰 − 𝒱‖⋄ = 2 > 2η; the bound that holds is ½‖𝒰 − 𝒱‖⋄ ≤ ‖U − V‖ ≤ Σ‖V_k − U_k‖ (p. 23 uses ‖V − U‖ in the same way); excluded: nothing
--   - correction: average case ‖𝒰 − E𝒱‖⋄ ≤ 2Σ_k b_k → ‖𝒰 − E𝒱‖⋄ ≤ 4Σ_k b_k; reason: the printed constant is the mixing-lemma constant withdrawn on p. 16; counterexample: N = 1, U_1 = I, V_1 = exp(±iθX) w.p. ½: b_1 = 1 − cos θ, ‖𝒰 − E𝒱‖⋄ = 2 sin²θ > 2b_1 for θ ∈ (0, π/2); 4Σb_k follows from the corrected Lemma 3.4 / Lemma 3.1
--   - reading: ≲ suppresses absolute constants → one absolute C > 0 (quantified first) multiplying the square-root terms; the 2Σb_k terms keep their printed constant; reason: the printed '+ 2Σb_k' is explicit
--   - generalization: causality (Eq. (8)) and a_k, b_k > 0 → any measurable random unitaries (no causality assumption) and a_k, b_k ≥ 0; reason: the proof uses only E_{k−1} = E[· | V_{k−1}, …, V_1] and the bounds (9); causal sequences with positive constants are a special case
--   - encoding: E of a random diamond norm / trace norm → lower Lebesgue integrals of ℝ≥0∞-valued functions; reason: the integrands are nonnegative; avoids the Bochner default
--   - encoding: ‖Φ‖⋄ = max over pure |Ψ⟩ on ℂ^d ⊗ ℂ^d of ‖(Φ ⊗ I)(|Ψ⟩⟨Ψ|)‖₁ (Eq. (18), unnormalized) → published QDriftCompiler.diamondNorm: sup over all X on ℂ^d ⊗ ℂ^d with ‖X‖₁ = 1 of ‖(Φ ⊗ id)(X)‖₁, in ℝ≥0∞; ½‖·‖⋄ is diamondNorm/2; reason: for Hermiticity-preserving maps (every difference of channels used here) the supremum over trace-norm-one inputs is attained at a pure state, so the two agree
--   - encoding: random unitary V with average channel E𝒱(X) = E[VXV†] and mean EV → a measurable V : Ω → ℂ^{d×d}, unitary at every ω, on a probability space; EV entrywise integral; E𝒱 = avgChannel (defined on matrix units); reason: a random variable with any law; avgChannel equals E[VXV†] for bounded (unitary) V
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Theorem 3 (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Theorem 3** (general concentration bounds for products of random unitaries, p. 6;
corrected: worst case `2Σ(a_k + b_k)`, average case `4Σb_k`). There is an absolute constant
`C > 0` such that: let `V_1, …, V_N` be random unitaries on `n` qubits and `U_1, …, U_N` fixed
unitaries with `‖V_k − E_{k−1}V_k‖ ≤ a_k` and `‖E_{k−1}V_k − U_k‖ ≤ b_k` almost surely, where
`E_{k−1}V_k = E[V_k | V_{k−1}, …, V_1]` (Eq. (9)). With `V = V_N ⋯ V_1`, `U = U_N ⋯ U_1`,
`𝒱(X) = VXV†`, `𝒰(X) = UXU†` and `(E𝒱)(X) = E[VXV†]`:
(i) `‖𝒰 − 𝒱‖⋄ ≤ 2Σ_k (a_k + b_k)` almost surely (worst case);
(ii) `E‖𝒰 − 𝒱‖⋄ ≤ C √(n Σ_k a_k²) + 2Σ_k b_k` (typical case);
(iii) `E‖𝒰(ρ) − 𝒱(ρ)‖₁ ≤ C √(Σ_k a_k²) + 2Σ_k b_k` for every state `ρ` (fixed input);
(iv) `‖𝒰 − E𝒱‖⋄ ≤ 4Σ_k b_k` (average case). -/
theorem theorem_3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (N : ℕ), 1 ≤ N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : Fin N → Op (2 ^ n)) (V : Fin N → Ω → Op (2 ^ n)),
        (∀ k, IsUnitary (U k)) → (∀ k, Measurable (V k)) → (∀ k ω, IsUnitary (V k ω)) →
        ∀ (a b : Fin N → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) →
        (∀ k, ∀ᵐ ω ∂μ, opNorm (V k ω - condExpPast μ V k ω) ≤ a k) →
        (∀ k, ∀ᵐ ω ∂μ, opNorm (condExpPast μ V k ω - U k) ≤ b k) →
        (∀ᵐ ω ∂μ, diamondNorm (unitaryChannel (prodRev U) -
            unitaryChannel (prodRev fun k => V k ω)) ≤
          ENNReal.ofReal (2 * ∑ k, (a k + b k))) ∧
        (∫⁻ ω, diamondNorm (unitaryChannel (prodRev U) -
            unitaryChannel (prodRev fun k => V k ω)) ∂μ ≤
          ENNReal.ofReal (C * Real.sqrt (n * ∑ k, a k ^ 2) + 2 * ∑ k, b k)) ∧
        (∀ ρ : Op (2 ^ n), IsDensity ρ →
          ∫⁻ ω, ENNReal.ofReal (QAlgorithms.traceNorm
              (prodRev U * ρ * (prodRev U)ᴴ -
                (prodRev fun k => V k ω) * ρ * (prodRev fun k => V k ω)ᴴ)) ∂μ ≤
            ENNReal.ofReal (C * Real.sqrt (∑ k, a k ^ 2) + 2 * ∑ k, b k)) ∧
        diamondNorm (unitaryChannel (prodRev U) -
            avgChannel μ (fun ω => prodRev fun k => V k ω)) ≤
          ENNReal.ofReal (4 * ∑ k, b k) := by sorry

end QDriftConc
