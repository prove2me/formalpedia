-- Prove2me | Theorems.hex_8b.hex_8c.Thm_Scott1980_Neighborhood_Exercise722_empty_iff_equiv_emptyExpr
-- name    : Scott1980.Neighborhood.Exercise722.empty_iff_equiv_emptyExpr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:59.828684+00:00
-- url     : https://prove2.me/theorems/8b8c7675-5bc6-4167-a9aa-bd6bb3cfb88c
-- title:
--   Exercise722: empty iff equiv empty Expr
-- statement:
--   **Definition 7.1(ii), syntactically.** Inconsistency of `eₙ, eₘ` — emptiness of `Xₙ ∩ Xₘ` — is
--   exactly *language-equivalence of `cap eₙ eₘ` with `emptyExpr`*. Consistency (relation (ii)) is its
--   **negation**, so even (ii) is an instance of deciding language equivalence on `SExpr` (here:
--   equivalence to `∅`). Stated as an emptiness-equivalence to keep it choice-free (recovering a witnessing
--   element from `≠ ∅` is the one genuinely non-constructive step, and is not needed for the decision).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L226-L228
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L226-L228

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.empty_iff_equiv_emptyExpr (a b : SExpr) :
    denote (.cap a b) = (∅ : Set (List Bool)) ↔ denote (.cap a b) = denote emptyExpr := by sorry
