-- Prove2me | Theorems.hex_72.hex_95.Thm_DupuisDecoupling_Locking_lemma_I_8
-- name    : DupuisDecoupling.Locking.lemma_I_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:26.490425+00:00
-- url     : https://prove2.me/theorems/7295539c-c812-55ed-9e5e-bf118cd39160
-- title:
--   Lemma I.8 (corrected: rate $\alpha((1+\eta)\ln(1+\eta)-\eta)$, every $\eta>0$) — operator Chernoff bound
-- statement:
--   Let $X_1,\dots,X_M$ be i.i.d. random variables with values in $\mathrm{Pos}(A)$, $0\le X_j\le I$, with $\mathbb EX_j\ge\alpha I$, and let $\eta>0$. Then
--   $$\Pr\Big\{\frac1M\sum_{j=1}^MX_j\not\le(1+\eta)\,\mathbb EX_1\Big\}\le2|A|\exp\big(-M\alpha\,((1+\eta)\ln(1+\eta)-\eta)\big).$$
--   The random variables are $X_j(\omega)=f(\omega_j)$ for $\omega$ drawn from the product of $M$ copies of a probability measure $\nu$ on a measurable space $T$, with $f$ entrywise measurable; $\mathbb EX_1$ is the entrywise integral of $f$ (bounded, hence integrable).
--
--   Differences from the source:
--   - correction: 2|A| exp(−M αη²/(2 ln 2)) → 2|A| exp(−M α ((1 + η) ln(1 + η) − η)); reason: false as printed: for |A| = 1, X_j Bernoulli(0.01) (α = 0.01), η = 1/2, M = 20000, Pr{mean > 0.015} ≈ 1.4·10⁻¹¹ > 2e^{−25/ln 2} ≈ 4.3·10⁻¹⁶ (exact binomial tail); the true rate α((1+η)ln(1+η) − η) ≈ 0.108α is below the printed αη²/(2 ln 2) ≈ 0.180α. The corrected bound is Tropp 2012, Theorem 1.1, applied to Z_j = A^{−1/2}X_jA^{−1/2} (𝔼Z_j = I, Z_j ⩽ α^{−1}I), which even gives |A| in place of 2|A|
--   - generalization: 0 < η ⩽ 1/2 → every η > 0; reason: the corrected bound holds for all η > 0; Lemma 6.5 and Theorem 6.6 use it at η = k − 1 = 1
--   - encoding: X_1, …, X_M i.i.d. operator-valued random variables, A = 𝔼X_j → X_j(ω) = f(ω_j) under Measure.pi (fun _ => ν), 𝔼X_j entrywise (EX), Pr as Measure.real of the event; reason: every i.i.d. family has this form (take T the value space and ν the law); the symbol A of the statement is both the system and 𝔼X_j, which Lean separates
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.8, p. xvii

import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma I.8 (Operator Chernoff bound)** (p. xvii), corrected: rate
`α((1 + η) ln(1 + η) − η)` in place of `αη²/(2 ln 2)`, for every `η > 0`. Let `X_1, …, X_M` be
i.i.d. random operators on `A` with `0 ⩽ X_j ⩽ I` and `A = 𝔼 X_j ⩾ α I`. Then
`Pr{(1/M) Σ_j X_j ⋠ (1 + η) A} ⩽ 2|A| exp(−M α ((1 + η) ln(1 + η) − η))`.
The i.i.d. family is `X_j(ω) = f(ω_j)` under the product of `M` copies of a probability measure
`ν`; `f` is entrywise measurable and `𝔼 X_j` is taken entrywise (the entries are bounded, hence
integrable). -/
theorem lemma_I_8 {A T : Type} [Fintype A] [DecidableEq A] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (f : T → Matrix A A ℂ)
    (hf : ∀ i j, Measurable fun t => f t i j)
    (hpos : ∀ t, (f t).PosSemidef) (hle : ∀ t, (1 - f t).PosSemidef)
    (EX : Matrix A A ℂ) (hEX : ∀ i j, EX i j = ∫ t, f t i j ∂ν)
    (α : ℝ) (hα : (EX - (α : ℂ) • (1 : Matrix A A ℂ)).PosSemidef)
    (η : ℝ) (hη : 0 < η) (M : ℕ) :
    (Measure.pi fun _ : Fin M => ν).real
        {ω | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef}
      ≤ 2 * (Fintype.card A : ℝ) *
          Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η))) := by sorry

end DupuisDecoupling.Locking
