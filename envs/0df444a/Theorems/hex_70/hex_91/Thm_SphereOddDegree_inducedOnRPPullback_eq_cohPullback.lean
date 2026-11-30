-- Prove2me | Theorems.hex_70.hex_91.Thm_SphereOddDegree_inducedOnRPPullback_eq_cohPullback
-- name    : SphereOddDegree.inducedOnRPPullback_eq_cohPullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:22:45.711977+00:00
-- url     : https://prove2.me/theorems/7091282f-af16-5650-9390-a6e06423ec36
-- title:
--   Sphere Odd Degree: induced On RPPullback eq coh Pullback
-- statement:
--   The descended-odd-map pullback on `H^k(RP n; F₂)` is the cohomology pullback
--   of the descended map `fbar = inducedOnRP f hf`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L218-L220
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L218-L220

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

theorem SphereOddDegree.inducedOnRPPullback_eq_cohPullback {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (k : ℕ) :
    inducedOnRPPullback f hf k = cohPullback (TopCat.ofHom (inducedOnRP f hf)) k := by sorry
