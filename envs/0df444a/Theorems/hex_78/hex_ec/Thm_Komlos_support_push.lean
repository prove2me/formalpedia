-- Prove2me | Theorems.hex_78.hex_ec.Thm_Komlos_support_push
-- name    : Komlos.support_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:25:59.903804+00:00
-- url     : https://prove2.me/theorems/78ec49db-7df2-5705-9e41-f9d07fce4248
-- title:
--   Komlos: support push
-- statement:
--   The Komlos construction uses the support push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L38-L39
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L38-L39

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

theorem Komlos.support_push (P : E →₀ ℝ) : (push e he P).support = P.support.map ⟨e, he⟩ := by sorry
