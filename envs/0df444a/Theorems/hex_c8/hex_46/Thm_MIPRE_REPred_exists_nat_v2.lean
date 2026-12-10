-- Prove2me | Theorems.hex_c8.hex_46.Thm_MIPRE_REPred_exists_nat_v2
-- name    : MIPRE.REPred.exists_nat_v2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:33:20.349416+00:00
-- url     : https://prove2.me/theorems/c846671c-9542-5ad8-aa2a-4a42532f123a
-- title:
--   Lemma `MIPRE.REPred.exists_nat_v2`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.REPred.exists_nat`.
--
--   REPred fun a => ∃ n, R a n
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.REPred.exists_nat_v2 {α : Type*} [Primcodable α] {R : α → ℕ → Prop}
    (hR : ComputablePred fun p : α × ℕ => R p.1 p.2) : REPred fun a => ∃ n, R a n := by sorry
