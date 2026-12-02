-- Prove2me | Theorems.hex_bc.hex_07.Thm_Besicovitch_SixPointPacking_scaleRadii_score_ge
-- name    : Besicovitch.SixPointPacking.scaleRadii_score_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:26.226753+00:00
-- url     : https://prove2.me/theorems/bc079479-4077-5fba-8a1d-2075ba5b6779
-- title:
--   Six Point Packing: scale Radii score ge
-- statement:
--   The score after shrinking has an explicit lower bound from the original diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L82-L109
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L82-L109

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.scaleRadii_score_ge (packing : SixPointPacking configuration)
    {s β q lower : ℝ} (hs : 0 < s) (hβ : 0 < β) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hgain : s ≤ β * q) (hscore : 0 ≤ packing.score s)
    (hlower : lower ≤ packing.virtualDiameter) :
    lower * (β * q - s) / (2 * s * β) ≤
      (packing.scaleRadii q hq hq1).score β := by sorry
