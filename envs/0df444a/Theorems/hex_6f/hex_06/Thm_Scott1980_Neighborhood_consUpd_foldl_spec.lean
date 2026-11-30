-- Prove2me | Theorems.hex_6f.hex_06.Thm_Scott1980_Neighborhood_consUpd_foldl_spec
-- name    : Scott1980.Neighborhood.consUpd_foldl_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:19.786195+00:00
-- url     : https://prove2.me/theorems/6f0605b0-56e4-5f3e-b90e-1faa991ceab4
-- title:
--   Neighborhood: cons Upd foldl spec
-- statement:
--   **Single-pass consistency fold — correctness.** Starting from index `a` (an index of `X a`) with
--   flag `1`, the final flag is `1` iff the running intersection of `X a` with the selected components is
--   a neighbourhood. Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L419-L463
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L419-L463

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

theorem Scott1980.Neighborhood.consUpd_foldl_spec (projFn fc : ℕ → ℕ)
    (hfc : ∀ s, fc s = 1 ↔ ∃ k, P.X k ⊆ P.X s.unpair.1 ∩ P.X s.unpair.2)
    (el : List ℕ) (b a : ℕ) :
    (List.foldl (fun s x => consUpd P projFn fc s x)
        (Nat.pair b (Nat.pair a 1)) el).unpair.2.unpair.2 = 1 ↔
      V.mem (interFrom P (P.X a) (List.map projFn (bitSelect el b))) := by sorry
