-- Prove2me | Theorems.hex_a8.hex_c9.Thm_SphereOddDegree_singularCohomologyPrism
-- name    : SphereOddDegree.singularCohomologyPrism
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:09.783692+00:00
-- url     : https://prove2.me/theorems/a8c9e397-7605-4383-acce-ebf2aeb02a08
-- title:
--   Sphere Odd Degree: singular Cohomology Prism
-- statement:
--   **The cohomology prism operator, discharged (unconditional).** For any
--   coefficient module `M : ModuleCat R`, the prism hypothesis holds: a topological
--   homotopy gives a chain homotopy of the singular chain maps with coefficients in
--   `M`. Witnessed by `singularChainHomotopyOfHomotopyModule`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L91-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L91-L93

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyPrism (R : Type) [CommRing R] (M : ModuleCat.{0} R) :
    SingularCohomologyPrism R M := by sorry
