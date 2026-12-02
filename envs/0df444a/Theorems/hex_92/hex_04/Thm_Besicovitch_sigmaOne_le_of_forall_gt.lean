-- Prove2me | Theorems.hex_92.hex_04.Thm_Besicovitch_sigmaOne_le_of_forall_gt
-- name    : Besicovitch.sigmaOne_le_of_forall_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:04.404161+00:00
-- url     : https://prove2.me/theorems/9204137f-df1a-5729-9812-43dee4036b8e
-- title:
--   Besicovitch: sigma One le of forall gt
-- statement:
--   Forcing rectifiability at every threshold above `b` proves `sigmaOne ≤ b`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L46-L52
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L46-L52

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

theorem Besicovitch.sigmaOne_le_of_forall_gt {b : ℝ} (hb : 0 ≤ b)
    (hforce : ∀ c : ℝ, b < c → ForcesOneRectifiability X (ENNReal.ofReal c)) :
    sigmaOne X ≤ b := by sorry
