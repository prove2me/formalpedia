-- Prove2me | Theorems.hex_7c.hex_8d.Thm_Scott1980_Neighborhood_antecedent_cons_iff
-- name    : Scott1980.Neighborhood.antecedent_cons_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:33.125396+00:00
-- url     : https://prove2.me/theorems/7c8d61bc-70a1-5a3a-88ff-0c2b6ec268e0
-- title:
--   Neighborhood: antecedent cons iff
-- statement:
--   The antecedent of Prop 3.9(i) — `{X_{e.1} ∣ e ∈ sub}` admits a common lower neighbourhood — is
--   exactly consistency of `{e.1 ∣ e ∈ sub}` in `𝒟₀` (in `interFrom` form). Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L556-L571
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L556-L571

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.antecedent_cons_iff (sub : List ℕ) :
    (∃ Z, V₀.mem Z ∧ ∀ e ∈ sub, Z ⊆ P₀.X e.unpair.1) ↔
      V₀.mem (interFrom P₀ V₀.master (sub.map (fun e => e.unpair.1))) := by sorry
