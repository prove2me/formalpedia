-- Prove2me | Theorems.hex_8f.hex_e1.Thm_MIPRE_REPred_union
-- name    : MIPRE.REPred.union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T14:49:15.669488+00:00
-- url     : https://prove2.me/theorems/8fe17ef8-7c45-5cd1-87f7-92699b473b7a
-- title:
--   Lemma `MIPRE.REPred.union`
-- statement:
--   The Lean lemma `MIPRE.REPred.union`, computability infrastructure for the mission on unital noise (arXiv:2609.39318).
--
--   REPred fun a => p a ∨ q a
-- source:
--   arXiv:2609.39318 -- computability infrastructure for the class IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.REPred.union {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by sorry
