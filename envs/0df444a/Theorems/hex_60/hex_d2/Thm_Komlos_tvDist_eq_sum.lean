-- Prove2me | Theorems.hex_60.hex_d2.Thm_Komlos_tvDist_eq_sum
-- name    : Komlos.tvDist_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:44:30.568581+00:00
-- url     : https://prove2.me/theorems/60d2d0a9-d32a-5b4b-8d54-f0d34380aa08
-- title:
--   Komlos: tv Dist eq sum
-- statement:
--   The Komlos construction uses the tv Dist eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L40-L45
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L40-L45

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.tvDist_eq_sum {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    tvDist P Q = 2⁻¹ * ∑ x ∈ s, |P x - Q x| := by sorry
