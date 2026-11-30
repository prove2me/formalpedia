-- Prove2me | Theorems.hex_76.hex_94.Thm_ConfFamily_TraceEquivFrom_append_right
-- name    : ConfFamily.TraceEquivFrom.append_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:43:52.822869+00:00
-- url     : https://prove2.me/theorems/7694d001-6ca6-4321-8ea0-fdc3643d9500
-- title:
--   Trace Equiv From: append right
-- statement:
--   The Trace Equiv From construction uses the append right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures/Family/Trace.lean#L191-L200
-- source:
--   https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures/Family/Trace.lean#L191-L200

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.Group.Defs
import Mathlib.Order.Basic
import Definitions.hex_1a.hex_c7.Def_EventStructures_Family_Basic
import Definitions.hex_3c.hex_5f.Def_EventStructures_Family_Trace
set_option autoImplicit true
variable {α L : Type*} (R : α → α → Prop) (lbl : α → L)
local infixr:60 " ≈ₜ " => TraceEquiv R
open ConfFamily
variable {L : Type*} {F : ConfFamily L}
open ConfFamily.TraceEquivFrom

theorem ConfFamily.TraceEquivFrom.append_right {c : Set F.Event} (t : List F.Event) {t₁ t₂ : List F.Event}
    (h : TraceEquivFrom F (reach F c t) t₁ t₂) :
    TraceEquivFrom F c (t ++ t₁) (t ++ t₂) := by sorry
