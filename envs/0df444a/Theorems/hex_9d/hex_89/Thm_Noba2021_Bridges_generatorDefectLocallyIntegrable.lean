-- Prove2me | Theorems.hex_9d.hex_89.Thm_Noba2021_Bridges_generatorDefectLocallyIntegrable
-- name    : Noba2021.Bridges.generatorDefectLocallyIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:23.812972+00:00
-- url     : https://prove2.me/theorems/9d89c2b3-08a6-5377-9232-35143be15812
-- title:
--   Local integrability of the actual discounted Lévy generator defect
-- statement:
--   Local density bounds and the quadratic jump remainder give joint integrability on every sufficiently small positive reserve neighborhood.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_43.hex_d2.Thm_Noba2021_Bridges_shiftedJumpProductIntegrable
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.generatorDefectLocallyIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (q : ℝ) :
    LocallyIntegrableOn (fun x => generator M w d e x-q*w x) (Ioi 0) volume := by sorry
