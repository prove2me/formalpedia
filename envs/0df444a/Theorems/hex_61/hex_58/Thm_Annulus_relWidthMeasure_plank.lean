-- Prove2me | Theorems.hex_61.hex_58.Thm_Annulus_relWidthMeasure_plank
-- name    : Annulus.relWidthMeasure_plank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:28.599821+00:00
-- url     : https://prove2.me/theorems/61585ef5-50b6-508c-8a72-23ec8142bfbd
-- title:
--   Annulus: rel Width Measure plank
-- statement:
--   Lemma 7.1 (relative-width measure): if the normal interval of a plank lies in `[-1, 1]`,
--   then `μ(P) = w(P) / 2`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L244-L254
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L244-L254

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

theorem Annulus.relWidthMeasure_plank (P : Plank) (ha : -1 ≤ P.a) (hb : P.b ≤ 1) :
    relWidthMeasure P.carrier = ENNReal.ofReal (P.width / 2) := by sorry
