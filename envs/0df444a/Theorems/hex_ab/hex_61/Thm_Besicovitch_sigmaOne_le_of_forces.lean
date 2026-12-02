-- Prove2me | Theorems.hex_ab.hex_61.Thm_Besicovitch_sigmaOne_le_of_forces
-- name    : Besicovitch.sigmaOne_le_of_forces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:13.824774+00:00
-- url     : https://prove2.me/theorems/ab61494e-6352-5c04-ae1a-bfc01e00b251
-- title:
--   Besicovitch: sigma One le of forces
-- statement:
--   An admissible nonnegative threshold bounds `sigmaOne` from above.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L39-L43
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L39-L43

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.sigmaOne_le_of_forces {b : ℝ} (hb : 0 ≤ b)
    (hforce : ForcesOneRectifiability X (ENNReal.ofReal b)) : sigmaOne X ≤ b := by sorry
