-- Prove2me | Theorems.hex_a7.hex_d2.Thm_Besicovitch_SixPointPacking_scaleRadii_score_pos
-- name    : Besicovitch.SixPointPacking.scaleRadii_score_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:51.329497+00:00
-- url     : https://prove2.me/theorems/a7d26d64-ccad-5053-bf60-1a5cf961c1b1
-- title:
--   Six Point Packing: scale Radii score pos
-- statement:
--   Shrinking by `q` gives positive score at `β` when `s < βq`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L112-L129
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L112-L129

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

theorem Besicovitch.SixPointPacking.scaleRadii_score_pos (packing : SixPointPacking configuration)
    {s β q lower : ℝ} (hs : 0 < s) (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1)
    (hgain : s < β * q) (hscore : 0 ≤ packing.score s)
    (hlower : lower ≤ packing.virtualDiameter) (hlower_pos : 0 < lower) :
    0 < (packing.scaleRadii q hq.le hq1).score β := by sorry
