-- Prove2me | Theorems.hex_66.hex_94.Thm_Besicovitch_SixPointPacking_score_eq_add_gain
-- name    : Besicovitch.SixPointPacking.score_eq_add_gain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:01.229567+00:00
-- url     : https://prove2.me/theorems/66948ac4-2237-5bb7-8e7f-686ea19bffae
-- title:
--   Six Point Packing: score eq add gain
-- statement:
--   Increasing the score parameter adds an explicit virtual-diameter gain.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L29-L36
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L29-L36

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.score_eq_add_gain (packing : SixPointPacking configuration) {s β : ℝ} (hs : 0 < s)
    (hsβ : s < β) :
    packing.score β = packing.score s + packing.virtualDiameter * (β - s) / (2 * s * β) := by sorry
