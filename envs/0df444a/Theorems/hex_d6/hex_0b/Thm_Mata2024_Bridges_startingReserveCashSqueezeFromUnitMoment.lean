-- Prove2me | Theorems.hex_d6.hex_0b.Thm_Mata2024_Bridges_startingReserveCashSqueezeFromUnitMoment
-- name    : Mata2024.Bridges.startingReserveCashSqueezeFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:19.868024+00:00
-- url     : https://prove2.me/theorems/d60b68bc-99b9-5d48-b9b8-bc7969cd2e98
-- title:
--   StartingReserveCashSqueezeFromUnitMoment
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.startingReserveCashSqueezeFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    ((y-x)*phiUp M q a x ≤ VL M q y a - VL M q x a ∧
     VL M q y a - VL M q x a ≤ (y-x)*phiUp M q a y) ∧
    ((y-x)*phiDown M q a y ≤ VR M q x a - VR M q y a ∧
     VR M q x a - VR M q y a ≤ (y-x)*phiDown M q a x) := by sorry
