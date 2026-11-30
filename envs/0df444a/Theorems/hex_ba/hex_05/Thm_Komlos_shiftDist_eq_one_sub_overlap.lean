-- Prove2me | Theorems.hex_ba.hex_05.Thm_Komlos_shiftDist_eq_one_sub_overlap
-- name    : Komlos.shiftDist_eq_one_sub_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:50:50.667912+00:00
-- url     : https://prove2.me/theorems/ba05eb16-9e14-43bd-87df-6dd30530dfee
-- title:
--   Komlos: shift Dist eq one sub overlap
-- statement:
--   The Komlos construction uses the shift Dist eq one sub overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L70-L73
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L70-L73

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.shiftDist_eq_one_sub_overlap [AddCommGroup E] {P : E →₀ ℝ} (hP : IsDist P) (u : E) :
    shiftDist P u = 1 - overlap P (tr u P) := by sorry
