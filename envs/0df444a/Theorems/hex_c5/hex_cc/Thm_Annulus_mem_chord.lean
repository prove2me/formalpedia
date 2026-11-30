-- Prove2me | Theorems.hex_c5.hex_cc.Thm_Annulus_mem_chord
-- name    : Annulus.mem_chord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:38.259464+00:00
-- url     : https://prove2.me/theorems/c5cc6daf-195a-56c8-bb11-f69b4bd8aabe
-- title:
--   Annulus: mem chord
-- statement:
--   The Annulus construction uses the mem chord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L23-L25
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L23-L25

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.mem_chord {P : Plank} {x : Plane} :
    x ∈ chord P ↔ inner ℝ x P.n = P.mid ∧ ‖x‖ ≤ kRho := by sorry
