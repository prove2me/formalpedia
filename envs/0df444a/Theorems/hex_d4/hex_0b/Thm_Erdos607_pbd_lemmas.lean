-- Prove2me | Theorems.hex_d4.hex_0b.Thm_Erdos607_pbd_lemmas
-- name    : Erdos607.pbd_lemmas
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:37.486738+00:00
-- url     : https://prove2.me/theorems/d40bbd76-e42e-5d7e-a68d-a00869596ceb
-- title:
--   Erdos607: pbd lemmas
-- statement:
--   (a) Every block of P has size ≥ 2.
--       (b) PBD-pair property: for distinct x, y ∈ P there is a unique block
--           containing both. Uniqueness follows from the line_eq lemma.
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L165-L265
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean#L165-L265

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607

theorem Erdos607.pbd_lemmas (P : Finset (ℝ × ℝ)) :
    (∀ B ∈ blocks P, 2 ≤ B.card) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (∃! B, B ∈ blocks P ∧ x ∈ B ∧ y ∈ B)) := by sorry
