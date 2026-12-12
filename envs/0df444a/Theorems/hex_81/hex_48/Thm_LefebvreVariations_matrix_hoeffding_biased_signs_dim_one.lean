-- Prove2me | Theorems.hex_81.hex_48.Thm_LefebvreVariations_matrix_hoeffding_biased_signs_dim_one
-- name    : LefebvreVariations.matrix_hoeffding_biased_signs_dim_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T01:01:19.610657+00:00
-- url     : https://prove2.me/theorems/81483c69-c874-5e27-847f-2c26df9eec97
-- title:
--   Lefebvre's variations — the scalar case of the matrix Hoeffding bound for biased signs
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $\varepsilon_1,\dots,\varepsilon_m$ be independent random signs in $\{+1,-1\}$ with means $\mathbb{E}\varepsilon_i = y_i$, and let $a_1,\dots,a_m$ be real coefficients with $\sum_i a_i^2 \le \sigma^2$. Then for every $t \ge 0$,
--
--   $$\Pr\Bigl(\Bigl|\sum_i (\varepsilon_i - y_i)\,a_i\Bigr| \ge t\Bigr) \le 2\exp\bigl(-t^2/(2\sigma^2)\bigr),$$
--
--   and $\bigl|\sum_i (\varepsilon_i-y_i)a_i\bigr| \le \sigma\sqrt{2\log 4}$ with probability at least $1/2$. This is Hoeffding's inequality for bounded centred summands.
--
--   The proof controls the moment generating function of each centred sign: with $p=(1-y_i)/2$ the mgf is $p\,e^{2(1-p)u} + (1-p)e^{-2pu} \le e^{u^2/2}$, and independence turns this into the exponential bound by the usual Chernoff optimisation.
--
--   **Why this is a Lefebvre variation.** This is the scalar case $N=1$ of the matrix Hoeffding bound for biased signs: the one-dimensional shadow in which the matrix mgf argument collapses to Hoeffding's lemma for a single bounded variable.
--
--   **Formalization Note.** Coefficients are $1\times1$ symmetric matrices; the positive-semidefiniteness hypothesis at the $(0,0)$ entry is exactly $\sum_i a_i^2 \le \sigma^2$, and the operator norm is the absolute value.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963); parent statement SpencerEight.fact_4_7 (matrix Hoeffding bound for biased signs), here at dimension N = 1.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
open scoped ENNReal

/-- The scalar case `N = 1` of `SpencerEight.fact_4_7` (matrix Hoeffding bound for biased signs): for real coefficients
`a_i` with `∑ a_i² ≤ σ²` and independent signs `ε_i` of means `y_i`, `P(|∑ (ε_i - y_i) a_i| ≥ t) ≤ 2 exp(-t²/(2σ²))`, and
`|∑ (ε_i - y_i) a_i| ≤ σ √(2 log 4)` with probability at least `1/2`. This is Hoeffding's inequality for bounded summands.
Source: W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963) (cited from memory). -/
theorem matrix_hoeffding_biased_signs_dim_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m N : ℕ} (hN : 1 ≤ N) (hN1 : N = 1) (A : Fin m → Matrix (Fin N) (Fin N) ℝ) (hA : ∀ i, (A i).IsSymm)
    {σ : ℝ} (hσ : 0 < σ)
    (hS : (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) - ∑ i, A i ^ 2).PosSemidef)
    (ε : Fin m → Ω → ℝ) (hεm : ∀ i, Measurable (ε i)) (hεi : iIndepFun ε P)
    (hε : ∀ i ω, ε i ω = 1 ∨ ε i ω = -1) (y : Fin m → ℝ) (hy : ∀ i, ∫ ω, ε i ω ∂P = y i) :
    (∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ ‖∑ i, (ε i ω - y i) • A i‖} ≤
        ENNReal.ofReal (2 * N * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) ∧
    (1 / 2 : ℝ≥0∞) ≤
      P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ Real.sqrt (2 * σ ^ 2 * Real.log (4 * N))} := by sorry

end LefebvreVariations
