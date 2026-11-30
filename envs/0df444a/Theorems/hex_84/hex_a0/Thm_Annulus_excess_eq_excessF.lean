-- Prove2me | Theorems.hex_84.hex_a0.Thm_Annulus_excess_eq_excessF
-- name    : Annulus.excess_eq_excessF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:11.561291+00:00
-- url     : https://prove2.me/theorems/84a00924-c426-5987-9014-4c1fa516e322
-- title:
--   Annulus: excess eq excess F
-- statement:
--   The Annulus construction uses the excess eq excess F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L315-L316
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L315-L316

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

theorem Annulus.excess_eq_excessF (F : Finset Plank) : excess F = excessF (fun P : F => P.1) := by sorry
