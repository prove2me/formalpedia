-- Prove2me | Theorems.hex_6f.hex_56.Thm_SphereOddDegree_cochain_ext
-- name    : SphereOddDegree.cochain_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:43:02.465797+00:00
-- url     : https://prove2.me/theorems/6f56ad37-92aa-4c0d-a83d-9e51faf93970
-- title:
--   Sphere Odd Degree: cochain ext
-- statement:
--   **Cochain extensionality.** Two `p`-cochains are equal iff they agree on every
--   singular `p`-simplex. (The chain group is a coproduct of copies of `R`, so a map
--   out of it is determined by its values on the generators.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L84-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L84-L93

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochain_ext {R : Type} [CommRing R] {Z : TopCat.{0}} {p : ℕ}
    {φ ψ : singularCochainGroup R Z p}
    (h : ∀ τ, cochainEval p φ τ = cochainEval p ψ τ) : φ = ψ := by sorry
