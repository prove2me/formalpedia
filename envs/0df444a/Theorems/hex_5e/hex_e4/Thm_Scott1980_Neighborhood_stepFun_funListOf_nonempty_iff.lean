-- Prove2me | Theorems.hex_5e.hex_e4.Thm_Scott1980_Neighborhood_stepFun_funListOf_nonempty_iff
-- name    : Scott1980.Neighborhood.stepFun_funListOf_nonempty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:11.18016+00:00
-- url     : https://prove2.me/theorems/5ee4d77c-2978-5791-93b8-a8f370db3659
-- title:
--   Neighborhood: step Fun fun List Of nonempty iff
-- statement:
--   **Proposition 3.9(i) (Scott 1981, PRG-19), over coded entry-lists — choice-free.** The
--   function-space neighbourhood `⋂[X_{eᵢ}, Y_{eᵢ}]` coded by `el` is non-empty iff for every
--   sub-selection `sub ⊑ el` whose inputs `{X_{e} ∣ e ∈ sub}` admit a common lower neighbourhood
--   `Z ∈ 𝒟₀`, the intersection of the selected outputs `{Y_{e} ∣ e ∈ sub}` is a neighbourhood of `𝒟₁`.
--
--   * (⟹) is `interList_mem_of_stepFun_nonempty` (Milestone 1), pushed through `funPair`.
--   * (⟸) builds `leastMap`; its consistency hypothesis `hcons` is discharged for each input `X'` by
--     **filtering `el` with the decidable `𝒟₀`-inclusion `X' ⊆ X_e`** (supplied choice-free by `P₀`), so
--     that `interYs Δ₁ (funListOf el) X'` is exactly the intersection of the selected outputs.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L149-L211
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L149-L211

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.stepFun_funListOf_nonempty_iff (el : List ℕ) :
    (stepFun (funListOf P₀ P₁ el) : Set (ApproximableMap V₀ V₁)).Nonempty ↔
      ∀ sub : List ℕ, sub.Sublist el →
        (∃ Z, V₀.mem Z ∧ ∀ e ∈ sub, Z ⊆ P₀.X e.unpair.1) →
          V₁.mem (interList V₁.master (sub.map (fun e => P₁.X e.unpair.2))) := by sorry
