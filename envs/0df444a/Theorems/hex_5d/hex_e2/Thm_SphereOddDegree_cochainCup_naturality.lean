-- Prove2me | Theorems.hex_5d.hex_e2.Thm_SphereOddDegree_cochainCup_naturality
-- name    : SphereOddDegree.cochainCup_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:43:30.878316+00:00
-- url     : https://prove2.me/theorems/5de2d464-aed3-4dd9-8ff8-b5569a1c124b
-- title:
--   Sphere Odd Degree: cochain Cup naturality
-- statement:
--   **Naturality of the cup product (cochain level).**
--   `f^*(φ ⌣ ψ) = (f^* φ) ⌣ (f^* ψ)`. This is the cochain-level substrate for the
--   eventual cohomology-level `f^*(a ⌣ b) = f^* a ⌣ f^* b`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L215-L222
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L215-L222

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_naturality {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (p q : ℕ) (φ : singularCochainGroup R Y p) (ψ : singularCochainGroup R Y q) :
    cochainPullback f (p + q) (cochainCup p q φ ψ)
      = cochainCup p q (cochainPullback f p φ) (cochainPullback f q ψ) := by sorry
