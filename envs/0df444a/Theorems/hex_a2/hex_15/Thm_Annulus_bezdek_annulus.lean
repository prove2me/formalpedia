-- Prove2me | Theorems.hex_a2.hex_15.Thm_Annulus_bezdek_annulus
-- name    : Annulus.bezdek_annulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:08.260133+00:00
-- url     : https://prove2.me/theorems/a215b6d2-aa68-5171-b42e-9a6ae2d629d4
-- title:
--   Annulus: bezdek annulus
-- statement:
--   Theorem 7.2 (Bezdek's annulus theorem), assuming the quantitative overlap theorem
--   (Theorem 2.1) with its explicit constant `c_ov`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L414-L417
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L414-L417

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

theorem Annulus.bezdek_annulus (hov : OverlapTheoremWith cOv) :
    ∃ rStar > 0, ∀ F : Finset Plank,
      unitDisk \ closedBall 0 rStar ⊆ ⋃ P ∈ F, P.carrier → 2 ≤ ∑ P ∈ F, P.width := by sorry
