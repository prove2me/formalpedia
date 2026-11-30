-- Prove2me | Theorems.hex_96.hex_77.Thm_Komlos_overlap_eq_sum
-- name    : Komlos.overlap_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:11:48.228495+00:00
-- url     : https://prove2.me/theorems/96770ac5-f77a-4bb8-8574-b8d8e9e5359c
-- title:
--   Komlos: overlap eq sum
-- statement:
--   The Komlos construction uses the overlap eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L47-L50
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L47-L50

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.overlap_eq_sum {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    overlap P Q = ∑ x ∈ s, min (P x) (Q x) := by sorry
