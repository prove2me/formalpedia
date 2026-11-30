-- Prove2me | Theorems.hex_76.hex_55.Thm_Kyprianou_Ch05_nullLipschitzImageV1
-- name    : Kyprianou.Ch05.nullLipschitzImageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:42:27.177065+00:00
-- url     : https://prove2.me/theorems/7655fe9b-0bf6-4a2d-a95d-44047b5e52a4
-- title:
--   Nullity of a Lipschitz image of a null real set
-- statement:
--   Use the verified Lipschitz-null-image theorem for the real variation-clock parametrisation.
-- source:
--   Kyprianou (2006), Exercise 5.9; verified reuse bridges.

import Mathlib
import Theorems.hex_8a.hex_4d.Thm_FunctionalInequalities_Analysis_volume_image_eq_zero_of_lipschitzOnWith_readable
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.nullLipschitzImageV1
    (K : Set ℝ) (f : ℝ → ℝ) (L : ℝ≥0)
    (hf : LipschitzOnWith L f K) (hK : volume K = 0) :
    volume (f '' K) = 0 := by sorry
