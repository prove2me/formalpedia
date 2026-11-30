-- Prove2me | Theorems.hex_b4.hex_7e.Thm_Annulus_hole_eq_holeF
-- name    : Annulus.hole_eq_holeF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:13.586342+00:00
-- url     : https://prove2.me/theorems/b47ed95e-774c-51d8-97bc-c04e67c336b3
-- title:
--   Annulus: hole eq hole F
-- statement:
--   The Annulus construction uses the hole eq hole F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L318-L322
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L318-L322

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.hole_eq_holeF (F : Finset Plank) : hole F = holeF (fun P : F => P.1) := by sorry
