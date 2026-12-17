-- Prove2me | Theorems.hex_9c.hex_f5.Thm_BKMultiUnit_endpoint_revenue_bounds
-- name    : BKMultiUnit.endpoint_revenue_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:04:48.345366+00:00
-- url     : https://prove2.me/theorems/9cf55cc2-e0f1-5568-8469-ad29797f56fb
-- title:
--   Endpoint-reserve revenue and VCG threshold bounds
-- statement:
--   Let all bids have law $F$ supported below a nonnegative reserve $a$. Write $B_{n,p}$ for a binomial count with success probability $p=\Pr(V\ge a)$. At reserve $a$ the expected revenue equals
--   $$
--   a\,\mathbb E[\min(m,B_{n,p})].
--   $$
--   For any $z>0$ put $t=\Pr(B_{N,\Pr(V\ge z)}>s)$. Then
--   $$
--   s z t\le\mathrm{RevVCG}_{s:N}(F)\le s(z+a t).
--   $$
--   These finite-sample estimates relate the large-market comparisons to probabilities for counts of bids above a threshold.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, proof of Theorem 4.2, pp. 45–46 (order-statistic concentration), and proof of Theorem 5.2, pp. 51–53. Threshold estimates from the mechanism rules of Definition 2.1 and Lemma 2.1, pp. 9–10.

import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG

import Definitions.hex_7d.hex_c6.Def_matrix_completion_fixed_cardinality

open MeasureTheory Set MatrixCompletion
open scoped ENNReal

theorem BKMultiUnit.endpoint_revenue_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ᵐ x ∂μ, x ≤ a) (m n s N : ℕ) :
    revOPTWith m n μ a =
      ENNReal.ofReal (a * ∑ j ∈ Finset.range (n+1), (min m j : ℕ) * binomialCardinalityProb n j (μ.real (Ici a))) ∧
    ∀ z : ℝ, 0 < z →
      let t := 1-binomialLowerTailProb N s (μ.real (Ici z))
      ENNReal.ofReal ((s:ℝ)*z*t) ≤ revVCG s N μ ∧
      revVCG s N μ ≤ ENNReal.ofReal ((s:ℝ)*(z+a*t)) := by sorry
