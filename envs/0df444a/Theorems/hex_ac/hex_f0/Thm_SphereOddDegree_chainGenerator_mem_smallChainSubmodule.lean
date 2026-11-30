-- Prove2me | Theorems.hex_ac.hex_f0.Thm_SphereOddDegree_chainGenerator_mem_smallChainSubmodule
-- name    : SphereOddDegree.chainGenerator_mem_smallChainSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:23.5875+00:00
-- url     : https://prove2.me/theorems/acf01d92-d38b-593a-9215-aed8c98e2f82
-- title:
--   Sphere Odd Degree: chain Generator mem small Chain Submodule
-- statement:
--   Each small generator lies in the small-chain submodule.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean#L52-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean#L52-L56

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.chainGenerator_mem_smallChainSubmodule
    {𝒰 : OpenCoverData X} {n : ℕ} {σ : singularSimplices X n}
    (hσ : IsSmallSimplex 𝒰 σ) :
    chainGenerator R X n σ ∈ smallChainSubmodule R X 𝒰 n := by sorry
