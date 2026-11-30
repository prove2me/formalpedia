-- Prove2me | Theorems.hex_53.hex_4d.Thm_Scott1980_Neighborhood_Theorem614_exists_algebra_with_hom
-- name    : Scott1980.Neighborhood.Theorem614.exists_algebra_with_hom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:40.341815+00:00
-- url     : https://prove2.me/theorems/534d1a6b-3892-5966-b6a1-6d4ebbaeb5f9
-- title:
--   Theorem614: exists algebra with hom
-- statement:
--   **Theorem 6.14 (Scott 1981, PRG-19) — the canonical fixed point.** Under the hypotheses
--   (continuous on maps, monotone and continuous on domains, with a generating set `{Γ} ◁ T({Γ})`), the
--   iterated colimit `𝒟 = ⋃ₙ Tⁿ({Γ})` is a `T`-algebra whose structure map is an isomorphism
--   `T(𝒟) ≅ 𝒟` (the identity, since `T(𝒟) = 𝒟`), and there is a homomorphism from `𝒟` into every
--   `T`-algebra with a strict structure map (Theorem 6.9). This is Scott's *existence* of the initial
--   `T`-algebra.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L367-L370
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L367-L370

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}

theorem Scott1980.Neighborhood.Theorem614.exists_algebra_with_hom (s : Setup.{w}) :
    ∃ A : TAlgebra s.T, Nonempty (Iso (s.T.obj A.carrier) A.carrier) ∧
      ∀ B : TAlgebra s.T, IsStrict B.str → Nonempty (AlgHom A B) := by sorry
