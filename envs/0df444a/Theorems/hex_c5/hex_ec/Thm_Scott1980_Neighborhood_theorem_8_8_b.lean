-- Prove2me | Theorems.hex_c5.hex_ec.Thm_Scott1980_Neighborhood_theorem_8_8_b
-- name    : Scott1980.Neighborhood.theorem_8_8_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:23:14.696816+00:00
-- url     : https://prove2.me/theorems/c5ec759e-898e-5fa7-a828-de133c896363
-- title:
--   Neighborhood: theorem 8 8 b
-- statement:
--   **Theorem 8.8(b) (Scott 1981, PRG-19), final assembly.** If `D` is effectively given (via a
--   `ComputablePresentation P`), the general universality of `U` (Theorem 8.8(a)) can be witnessed by a
--   `D' : NeighborhoodSystem ℚ` that is *itself* effectively given (`P' : ComputablePresentation D'`),
--   isomorphic to `D`, a subsystem of `U`, **and** whose projection pair `i := (D' ◁ U).inj`,
--   `j := (D' ◁ U).proj` (Proposition 6.12) is computable in both directions relative to `P'` and `U`'s
--   own presentation `UComputablePresentation`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88g.lean#L37-L43
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88g.lean#L37-L43

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_92.hex_96.Def_Scott1980_Neighborhood_Theorem88g
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.theorem_8_8_b {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D) :
    ∃ (D' : NeighborhoodSystem ℚ) (P' : ComputablePresentation D') (h : D' ◁ U),
      (D ≅ᴰ D') ∧
        IsComputableMap P' UComputablePresentation h.inj ∧
        IsComputableMap UComputablePresentation P' h.proj := by sorry
