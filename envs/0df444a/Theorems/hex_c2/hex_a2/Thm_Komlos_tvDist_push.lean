-- Prove2me | Theorems.hex_c2.hex_a2.Thm_Komlos_tvDist_push
-- name    : Komlos.tvDist_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:16.326564+00:00
-- url     : https://prove2.me/theorems/c2a2842b-098d-41ae-92d8-68d31370fb7f
-- title:
--   Komlos: tv Dist push
-- statement:
--   The Komlos construction uses the tv Dist push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L54-L55
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L54-L55

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}

theorem Komlos.tvDist_push (P Q : E →₀ ℝ) : tvDist (push e he P) (push e he Q) = tvDist P Q := by sorry
