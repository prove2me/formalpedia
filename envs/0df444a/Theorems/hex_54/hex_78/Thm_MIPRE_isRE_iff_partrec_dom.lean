-- Prove2me | Theorems.hex_54.hex_78.Thm_MIPRE_isRE_iff_partrec_dom
-- name    : MIPRE.isRE_iff_partrec_dom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T13:44:22.085687+00:00
-- url     : https://prove2.me/theorems/54783d99-8c71-5669-94bd-020a4146a97e
-- title:
--   Lemma `MIPRE.isRE_iff_partrec_dom`
-- statement:
--   The Lean lemma `MIPRE.isRE_iff_partrec_dom`, computability infrastructure for the mission on unital noise (arXiv:2609.39318).
--
--   BitStr →. Unit, Partrec f ∧ ∀ z, (f z).Dom ↔ z ∈ L
-- source:
--   arXiv:2609.39318 -- computability infrastructure for the class IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.isRE_iff_partrec_dom (L : Set BitStr) :
    IsRE L ↔ ∃ f : BitStr →. Unit, Partrec f ∧ ∀ z, (f z).Dom ↔ z ∈ L := by sorry
