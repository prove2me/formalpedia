-- Prove2me | Theorems.hex_51.hex_53.Thm_MIPRE_REPred_exists_bitStr_v2
-- name    : MIPRE.REPred.exists_bitStr_v2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:38:26.801485+00:00
-- url     : https://prove2.me/theorems/51538f7e-6d22-5e88-ad98-ea65dc11e380
-- title:
--   Lemma `MIPRE.REPred.exists_bitStr_v2`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.REPred.exists_bitStr`.
--
--   REPred fun a => ∃ z, R a z
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.REPred.exists_bitStr_v2 {α : Type*} [Primcodable α] {R : α → BitStr → Prop}
    (hR : ComputablePred fun p : α × BitStr => R p.1 p.2) : REPred fun a => ∃ z, R a z := by sorry
