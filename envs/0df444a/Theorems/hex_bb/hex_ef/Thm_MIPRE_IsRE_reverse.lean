-- Prove2me | Theorems.hex_bb.hex_ef.Thm_MIPRE_IsRE_reverse
-- name    : MIPRE.IsRE.reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:45:29.014272+00:00
-- url     : https://prove2.me/theorems/bbefccc8-16cb-56ec-92f5-d383078020fd
-- title:
--   Lemma `MIPRE.IsRE.reverse`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.IsRE.reverse`.
--
--   IsRE {z | z.reverse ∈ L}
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.IsRE.reverse {L : Set BitStr} (hL : IsRE L) : IsRE {z | z.reverse ∈ L} := by sorry
