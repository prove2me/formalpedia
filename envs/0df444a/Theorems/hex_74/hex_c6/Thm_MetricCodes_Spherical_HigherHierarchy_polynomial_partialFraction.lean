-- Prove2me | Theorems.hex_74.hex_c6.Thm_MetricCodes_Spherical_HigherHierarchy_polynomial_partialFraction
-- name    : MetricCodes.Spherical.HigherHierarchy.polynomial_partialFraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:34.786068+00:00
-- url     : https://prove2.me/theorems/74c6ca90-704e-4a68-bc83-1389126b88d6
-- title:
--   MetricCodes.Spherical.HigherHierarchy.polynomial_partialFraction
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
open MeasureTheory
open scoped BigOperators Interval

theorem MetricCodes.Spherical.HigherHierarchy.polynomial_partialFraction {r : ℕ}
    {x : Fin (r + 1) → ℝ} (hx : Function.Injective x)
    (P : Polynomial ℝ)
    (hdegree : P.degree <
      (Finset.univ : Finset (Fin (r + 1))).card)
    {z : ℝ} (hz : ∀ i : Fin (r + 1), z ≠ x i) :
    P.eval z / (∏ i : Fin (r + 1), (z - x i)) =
      ∑ i : Fin (r + 1),
        (P.eval (x i) /
          (∏ j ∈ Finset.univ.erase i, (x i - x j))) /
            (z - x i) := by sorry
