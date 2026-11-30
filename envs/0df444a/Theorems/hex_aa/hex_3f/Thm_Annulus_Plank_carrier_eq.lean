-- Prove2me | Theorems.hex_aa.hex_3f.Thm_Annulus_Plank_carrier_eq
-- name    : Annulus.Plank.carrier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:20.893899+00:00
-- url     : https://prove2.me/theorems/aa3f7d45-82da-597b-9775-3d2d7790e6e6
-- title:
--   Plank: carrier eq
-- statement:
--   The Plank construction uses the carrier eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L246-L248
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L246-L248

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
open Annulus.Plank

theorem Annulus.Plank.carrier_eq (P : Plank) :
    P.carrier = {x | |inner ℝ x P.n - P.mid| ≤ P.width / 2} := by sorry
