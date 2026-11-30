-- Prove2me | Theorems.hex_c6.hex_dd.Thm_P2M_Scott1980_Neighborhood_Exercise722_catEps_mem__Closure_iff_a4bfae5bfc55
-- name    : P2M_Scott1980_Neighborhood_Exercise722_catEps_mem__Closure_iff_a4bfae5bfc55
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:42:03.291844+00:00
-- url     : https://prove2.me/theorems/c6ddf7a0-3e45-5156-afa2-e39c7a9ff056
-- title:
--   P2 M Scott1980 Neighborhood Exercise722 cat Eps mem  Closure iff a4bfae5bfc55: P2 M Scott1980 Neighborhood Exercise722 cat Eps mem  Closure iff a4bfae5bfc55
-- statement:
--   ε-closure: the only ε-edges go from an `inl`-accept state to `inr`-start states, so the closure
--   of `T` adds `inr '' M₂.start` exactly when `T` already contains some `inl`-accept state.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L68-L90
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L68-L90

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)

theorem P2M_Scott1980_Neighborhood_Exercise722_catEps_mem__Closure_iff_a4bfae5bfc55 (T : Set (σ₁ ⊕ σ₂)) (s : σ₁ ⊕ σ₂) :
    s ∈ (catEps M₁ M₂).εClosure T ↔
      s ∈ T ∨ ((∃ q ∈ M₁.accept, (inl q : σ₁ ⊕ σ₂) ∈ T) ∧ s ∈ inr '' M₂.start) := by sorry

alias «Scott1980».«Neighborhood».«Exercise722».«catEps_mem_εClosure_iff» := P2M_Scott1980_Neighborhood_Exercise722_catEps_mem__Closure_iff_a4bfae5bfc55
