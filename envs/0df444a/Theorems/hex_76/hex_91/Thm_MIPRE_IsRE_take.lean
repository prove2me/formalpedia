-- Prove2me | Theorems.hex_76.hex_91.Thm_MIPRE_IsRE_take
-- name    : MIPRE.IsRE.take
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:43:12.74683+00:00
-- url     : https://prove2.me/theorems/7691e71b-4aea-5dda-a35b-1aac3128db14
-- title:
--   Lemma `MIPRE.IsRE.take`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.IsRE.take`.
--
--   IsRE {z | z.take n ∈ L}
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.IsRE.take {L : Set BitStr} (hL : IsRE L) (n : ℕ) : IsRE {z | z.take n ∈ L} := by sorry
