-- Prove2me | Theorems.hex_75.hex_b2.Thm_Komlos_mean_push
-- name    : Komlos.mean_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:28:22.754913+00:00
-- url     : https://prove2.me/theorems/75b20c16-bb1b-48f9-a479-f15fc5908e4e
-- title:
--   Komlos: mean push
-- statement:
--   The Komlos construction uses the mean push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L66-L67
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L66-L67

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

theorem Komlos.mean_push [Module ℝ F] (P : E →₀ ℝ) : mean (push e he P) = P.sum fun x r ↦ r • e x := by sorry
