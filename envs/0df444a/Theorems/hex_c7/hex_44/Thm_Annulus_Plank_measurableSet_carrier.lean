-- Prove2me | Theorems.hex_c7.hex_44.Thm_Annulus_Plank_measurableSet_carrier
-- name    : Annulus.Plank.measurableSet_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:00.624777+00:00
-- url     : https://prove2.me/theorems/c744902e-0e7b-58b7-a306-d246b6827363
-- title:
--   Plank: measurable Set carrier
-- statement:
--   The Plank construction uses the measurable Set carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L81-L85
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L81-L85

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.Plank.measurableSet_carrier (P : Plank) : MeasurableSet P.carrier := by sorry
