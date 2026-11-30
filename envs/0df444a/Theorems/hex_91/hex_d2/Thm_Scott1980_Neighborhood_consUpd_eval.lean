-- Prove2me | Theorems.hex_91.hex_d2.Thm_Scott1980_Neighborhood_consUpd_eval
-- name    : Scott1980.Neighborhood.consUpd_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:37.959393+00:00
-- url     : https://prove2.me/theorems/91d22093-538d-45b6-a1de-0e9ed20d8236
-- title:
--   Neighborhood: cons Upd eval
-- statement:
--   The Neighborhood construction uses the cons Upd eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L392-L400
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L392-L400

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.consUpd_eval (projFn fc : ℕ → ℕ) (b idx flag x : ℕ) :
    consUpd P projFn fc (Nat.pair b (Nat.pair idx flag)) x =
      selectFn (b % 2)
        (Nat.pair (b / 2)
          (Nat.pair (P.inter idx (projFn x))
            (selectFn flag (isOne (fc (Nat.pair idx (projFn x)))) 0)))
        (Nat.pair (b / 2) (Nat.pair idx flag)) := by sorry
