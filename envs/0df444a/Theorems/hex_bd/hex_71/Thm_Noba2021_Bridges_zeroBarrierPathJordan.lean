-- Prove2me | Theorems.hex_bd.hex_71.Thm_Noba2021_Bridges_zeroBarrierPathJordan
-- name    : Noba2021.Bridges.zeroBarrierPathJordan
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:43:21.895033+00:00
-- url     : https://prove2.me/theorems/bd71c7ee-83dc-520d-b34f-252b977b5902
-- title:
--   Zero-barrier regulator measures are mutually singular
-- statement:
--   The time-zero atom and positive/negative cumulative variation produce the mutually singular Stieltjes cash measures required by the benchmark.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_48.hex_5a.Thm_Noba2021_Bridges_zeroBarrierVariationPair
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_1f.hex_22.Thm_Noba2021_Bridges_zeroPathExtendedVariation
import Theorems.hex_06.hex_20.Thm_Noba2021_Bridges_minimalVariationMutuallySingular
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.zeroBarrierPathJordan (X : ℝ≥0 → ℝ) (x : ℝ)
    (h0 : X 0 = 0) (hV : LocallyBoundedVariationOn X univ)
    (hX : ∀ t, ContinuousWithinAt X (Ici t) t) :
    let V := variationOnFromTo X univ 0
    let L := fun t => (V t + X t) / 2 + max x 0
    let R := fun t => (V t - X t) / 2 + max (-x) 0
    pathMeasure L ⟂ₘ pathMeasure R := by sorry
