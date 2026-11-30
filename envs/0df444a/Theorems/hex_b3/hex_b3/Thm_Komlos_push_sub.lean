-- Prove2me | Theorems.hex_b3.hex_b3.Thm_Komlos_push_sub
-- name    : Komlos.push_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:43.230072+00:00
-- url     : https://prove2.me/theorems/b3b3ee9a-970d-46f8-9f90-ade01f271e7d
-- title:
--   Komlos: push sub
-- statement:
--   The Komlos construction uses the push sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L51-L52
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L51-L52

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

theorem Komlos.push_sub (P Q : E →₀ ℝ) : push e he (P - Q) = push e he P - push e he Q := by sorry
