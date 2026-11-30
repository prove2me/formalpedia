-- Prove2me | Theorems.hex_a2.hex_c5.Thm_P2M_Annulus_bezdek_annulus__524f0e651226
-- name    : P2M_Annulus_bezdek_annulus__524f0e651226
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:28:29.451632+00:00
-- url     : https://prove2.me/theorems/a2c58d5b-69e5-4e49-ad2b-22039d7ccda1
-- title:
--   P2 M Annulus bezdek annulus  524f0e651226: P2 M Annulus bezdek annulus  524f0e651226
-- statement:
--   Bezdek's annulus theorem, unconditional form.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Main.lean#L26-L30
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Main.lean#L26-L30

module
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
noncomputable section
open Annulus

theorem P2M_Annulus_bezdek_annulus__524f0e651226 :
    ∃ rStar > 0, ∀ F : Finset Plank,
      unitDisk \ closedBall 0 rStar ⊆ ⋃ P ∈ F, P.carrier → 2 ≤ ∑ P ∈ F, P.width := by sorry

alias «Annulus».«bezdek_annulus'» := P2M_Annulus_bezdek_annulus__524f0e651226
