-- Prove2me | Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law
-- name    : BKMultiUnit.order_statistic_quantile_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:19:21.508845+00:00
-- url     : https://prove2.me/theorems/5120529b-42f3-51da-9b0b-e17cde923ea8
-- title:
--   Value order statistics as quantile transforms of uniform order statistics
-- statement:
--   Let $1\le k\le N$, let $V_{[k]}$ be the $k$-th highest of $N$ independent samples from a nonnegative value distribution $F$, and write $U_{k:N}$ for the $k$-th smallest of $N$ uniform quantiles. For every nonnegative measurable test function $f$,
--   $$
--   \mathbb E[f(V_{[k]})]=\mathbb E[f(F^{-1}(1-U_{k:N}))].
--   $$
--   Here the order-statistic quantile has the beta density specified in Section 4.3. Counting ties with multiplicity allows the identity to include valuation laws with atoms.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Section 4.3, pp. 19–20, order-statistic density and the quantile conditioning in the proof of Lemma 4.4.

import Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw
import Definitions.hex_47.hex_d9.Def_BKMultiUnit_kthHighest
import Definitions.hex_97.hex_45.Def_BKMultiUnit_upperQuantile
import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.order_statistic_quantile_law {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (μ : Measure ℝ) (hμ : IsValueDist μ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : Fin N → ℝ, f (kthHighest k v).toReal ∂Measure.pi (fun _ : Fin N => μ)) =
    ∫⁻ q, f (upperQuantile μ q) ∂orderStatLaw k N := by sorry
