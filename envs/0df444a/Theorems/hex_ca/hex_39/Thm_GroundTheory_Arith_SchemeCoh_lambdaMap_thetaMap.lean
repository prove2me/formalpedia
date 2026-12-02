-- Prove2me | Theorems.hex_ca.hex_39.Thm_GroundTheory_Arith_SchemeCoh_lambdaMap_thetaMap
-- name    : GroundTheory.Arith.SchemeCoh.lambdaMap_thetaMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:23.148154+00:00
-- url     : https://prove2.me/theorems/ca396aa2-46c2-5d1c-947d-59affff2adf5
-- title:
--   Scheme Coh: lambda Map theta Map
-- statement:
--   The Scheme Coh construction uses the lambda Map theta Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L180-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L180-L193

import Mathlib
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Definitions.hex_92.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackBaseChange
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
variable (hF : IsCoherent F) (hV : IsAffineOpen V)
include hF hV

theorem GroundTheory.Arith.SchemeCoh.lambdaMap_thetaMap (x : polySec I F V) : lambdaMap I F V (thetaMap hF hV x) = x := by sorry
