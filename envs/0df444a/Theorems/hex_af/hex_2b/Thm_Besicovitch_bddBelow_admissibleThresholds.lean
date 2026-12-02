-- Prove2me | Theorems.hex_af.hex_2b.Thm_Besicovitch_bddBelow_admissibleThresholds
-- name    : Besicovitch.bddBelow_admissibleThresholds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:48.95278+00:00
-- url     : https://prove2.me/theorems/af2bf631-5ec9-5481-b814-729c0e5b6060
-- title:
--   Besicovitch: bdd Below admissible Thresholds
-- statement:
--   The admissible thresholds are bounded below, by `0`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L34-L36
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L34-L36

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

theorem Besicovitch.bddBelow_admissibleThresholds :
    BddBelow {β : ℝ | 0 ≤ β ∧ ForcesOneRectifiability X (ENNReal.ofReal β)} := by sorry
