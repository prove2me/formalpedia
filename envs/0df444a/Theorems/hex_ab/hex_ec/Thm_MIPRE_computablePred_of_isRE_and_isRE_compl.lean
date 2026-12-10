-- Prove2me | Theorems.hex_ab.hex_ec.Thm_MIPRE_computablePred_of_isRE_and_isRE_compl
-- name    : MIPRE.computablePred_of_isRE_and_isRE_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T14:08:43.86584+00:00
-- url     : https://prove2.me/theorems/abec2356-b45a-5e28-b992-86601bdc4c84
-- title:
--   Lemma `MIPRE.computablePred_of_isRE_and_isRE_compl`
-- statement:
--   The Lean lemma `MIPRE.computablePred_of_isRE_and_isRE_compl`, computability infrastructure for the mission on unital noise (arXiv:2609.39318).
--
--   ComputablePred (· ∈ L)
-- source:
--   arXiv:2609.39318 -- computability infrastructure for the class IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.computablePred_of_isRE_and_isRE_compl {L : Set BitStr}
    (hL : IsRE L) (hc : IsRE {z | z ∉ L}) : ComputablePred (· ∈ L) := by sorry
