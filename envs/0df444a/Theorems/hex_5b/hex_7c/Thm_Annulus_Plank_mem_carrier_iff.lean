-- Prove2me | Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff
-- name    : Annulus.Plank.mem_carrier_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:08.624065+00:00
-- url     : https://prove2.me/theorems/5b7c8525-abdf-5f38-ae03-d827eb3feaad
-- title:
--   Plank: mem carrier iff
-- statement:
--   The Plank construction uses the mem carrier iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L241-L244
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L241-L244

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

theorem Annulus.Plank.mem_carrier_iff (P : Plank) (x : Plane) :
    x ∈ P.carrier ↔ |inner ℝ x P.n - P.mid| ≤ P.width / 2 := by sorry
