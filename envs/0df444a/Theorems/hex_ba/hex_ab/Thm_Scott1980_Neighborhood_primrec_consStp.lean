-- Prove2me | Theorems.hex_ba.hex_ab.Thm_Scott1980_Neighborhood_primrec_consStp
-- name    : Scott1980.Neighborhood.primrec_consStp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:26.970007+00:00
-- url     : https://prove2.me/theorems/baabfa05-6c92-585e-b792-9811076d33e0
-- title:
--   Neighborhood: primrec cons Stp
-- statement:
--   The Neighborhood construction uses the primrec cons Stp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L492-L509
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L492-L509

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

theorem Scott1980.Neighborhood.primrec_consStp {projFn fc : ℕ → ℕ} (hprojp : Nat.Primrec projFn) (hfcp : Nat.Primrec fc) :
    Nat.Primrec (consStp P projFn fc) := by sorry
