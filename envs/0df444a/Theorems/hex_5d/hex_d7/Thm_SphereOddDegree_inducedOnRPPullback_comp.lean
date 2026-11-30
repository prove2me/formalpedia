-- Prove2me | Theorems.hex_5d.hex_d7.Thm_SphereOddDegree_inducedOnRPPullback_comp
-- name    : SphereOddDegree.inducedOnRPPullback_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:17:18.301471+00:00
-- url     : https://prove2.me/theorems/5dd74f9e-b9bf-51a7-b1b0-d1c3af47310f
-- title:
--   Sphere Odd Degree: induced On RPPullback comp
-- statement:
--   Contravariant functoriality of the descended pullback: the pullback of the
--   descent of `g ∘ f` is `gbar^*` followed by `fbar^*` (the order is reversed, since
--   cohomology is contravariant).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L104-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L104-L113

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

theorem SphereOddDegree.inducedOnRPPullback_comp {n : ℕ} (f g : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (hg : IsOddMap g) (k : ℕ) :
    inducedOnRPPullback (g.comp f) (hg.comp hf) k
      = inducedOnRPPullback g hg k ≫ inducedOnRPPullback f hf k := by sorry
