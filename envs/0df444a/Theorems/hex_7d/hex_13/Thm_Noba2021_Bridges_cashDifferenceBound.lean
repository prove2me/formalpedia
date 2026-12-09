-- Prove2me | Theorems.hex_7d.hex_13.Thm_Noba2021_Bridges_cashDifferenceBound
-- name    : Noba2021.Bridges.cashDifferenceBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:38:15.167114+00:00
-- url     : https://prove2.me/theorems/7d133590-bb90-5dcb-8672-fb051f4d5d1a
-- title:
--   Discounted comparison of two cumulative cash paths
-- statement:
--   If the pathwise difference is monotone and bounded by epsilon, the discounted cash difference is between zero and epsilon.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_36.hex_fc.Thm_Noba2021_Bridges_cashPathAdd
import Theorems.hex_59.hex_82.Thm_Noba2021_Bridges_boundedCumulativeCash
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cashDifferenceBound (A B : ℝ≥0 → ℝ)
    (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (q e : ℝ) (hq : 0 ≤ q)
    (hm : Monotone (fun t => A t-B t))
    (hbd : ∀ t, A t-B t ∈ Icc 0 e) :
    discountedIntegral q B ≤ discountedIntegral q A ∧
      discountedIntegral q A ≤ discountedIntegral q B + ENNReal.ofReal e := by sorry
