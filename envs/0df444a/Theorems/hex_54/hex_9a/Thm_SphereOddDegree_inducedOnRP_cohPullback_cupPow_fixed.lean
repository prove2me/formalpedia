-- Prove2me | Theorems.hex_54.hex_9a.Thm_SphereOddDegree_inducedOnRP_cohPullback_cupPow_fixed
-- name    : SphereOddDegree.inducedOnRP_cohPullback_cupPow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:38:10.64214+00:00
-- url     : https://prove2.me/theorems/549a8543-141f-53ca-ad85-774b3b9a8ec8
-- title:
--   Sphere Odd Degree: induced On RP coh Pullback cup Pow fixed
-- statement:
--   **Cohomology-level fixed-point powers for the descended odd map on `RP n`.**
--   If a degree-one mod-2 cohomology class `a ∈ H¹(RP n; F₂)` is fixed by the pullback
--   of the descended odd map `fbar = inducedOnRP f hf` (i.e. `fbar^* a = a`), then so
--   are all its cup powers: `fbar^*(aⁿ) = aⁿ`.
--
--   This is the cohomology-level implication `fbar^*(α)=α ⟹ fbar^*(αⁿ)=αⁿ`, using
--   the `ZMod 2` cup product `cupZMod2` and its powers `cupPowZMod2` from
--   `CohomologyCupProduct.lean`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L230-L234
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L230-L234

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_cohPullback_cupPow_fixed {n : ℕ} (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (a : cohomologyZMod2 (TopCat.of (RP n)) 1)
    (ha : (cohPullback (TopCat.ofHom (inducedOnRP f hf)) 1).hom a = a) (k : ℕ) :
    (cohPullback (TopCat.ofHom (inducedOnRP f hf)) k).hom (cupPowZMod2 a k) = cupPowZMod2 a k := by sorry
