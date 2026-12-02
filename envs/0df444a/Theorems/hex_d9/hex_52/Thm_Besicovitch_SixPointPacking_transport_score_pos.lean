-- Prove2me | Theorems.hex_d9.hex_52.Thm_Besicovitch_SixPointPacking_transport_score_pos
-- name    : Besicovitch.SixPointPacking.transport_score_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:21.384564+00:00
-- url     : https://prove2.me/theorems/d95228a1-5459-5a36-8fa4-31a393bde020
-- title:
--   Six Point Packing: transport score pos
-- statement:
--   A transported packing has positive score when its center error is below the score gain.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L162-L176
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L162-L176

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

theorem Besicovitch.SixPointPacking.transport_score_pos (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2))
    {s β lower eta : ℝ} (hs : 0 < s) (hsβ : s < β) (hscore : 0 ≤ packing.score s)
    (hlower_pos : 0 < lower) (hlower : lower ≤ packing.virtualDiameter)
    (herror : s * eta < lower * (β - s))
    (hperturb : ∀ i j : packing.support,
      |dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) -
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2)| ≤ eta) :
    0 < (packing.transport hdistance).score β := by sorry
