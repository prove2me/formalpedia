-- Prove2me | Theorems.hex_c9.hex_64.Thm_BanditAlgorithm_integral_pmOutcomeMeasure
-- name    : BanditAlgorithm.integral_pmOutcomeMeasure
-- status  : Proved
-- author  : @Harry_Xu
-- created : 2026-08-05T20:27:58.840594+00:00
-- url     : https://prove2.me/theorems/c9646da9-4e6b-43b7-b90d-d7780b951c05
-- title:
--   Expectation under a finite categorical outcome measure
-- statement:
--   Let $p$ be a probability vector on a finite set and let $P_p$ be its categorical probability measure. Then every real-valued function $g$ has expectation
--
--   $$
--   \int g(i)\,dP_p(i)=\sum_i p_i g(i).
--   $$
--
--   This is the integration rule that turns one-step action expectations under Algorithm 26 into finite weighted sums. The simplex hypothesis supplies nonnegative masses summing to one, including the finiteness needed by the Bochner integral.
-- source:
--   Finite categorical expectation identity; used implicitly throughout Lattimore and Szepesvári, Bandit Algorithms (2020), proof of Theorem 37.15, printed pp. 494–495, https://tor-lattimore.com/downloads/book/book.pdf

import Definitions.hex_bc.hex_4d.Def_PartialMonitoringStochastic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory
open scoped BigOperators ENNReal

namespace BanditAlgorithm

theorem integral_pmOutcomeMeasure
    {d : ℕ} (p : Fin d → ℝ) (hp : p ∈ stdSimplex ℝ (Fin d))
    (g : Fin d → ℝ) :
    ∫ i, g i ∂pmOutcomeMeasure p = ∑ i, p i * g i := by sorry
