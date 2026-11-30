-- Prove2me | Theorems.hex_76.hex_cd.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_closedImmersion_stdOpen
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.exists_closedImmersion_stdOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:57:16.235138+00:00
-- url     : https://prove2.me/theorems/76cde8cb-9274-5d21-b20e-c262be1e38fe
-- title:
--   Proj Space: exists closed Immersion std Open
-- statement:
--   The Proj Space construction uses the exists closed Immersion std Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowLocal.lean#L51-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowLocal.lean#L51-L87

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_5d.hex_67.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowLocal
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
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A]

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.exists_closedImmersion_stdOpen {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (c : U.toScheme ⟶ (stdOpen A n 0).toScheme), IsClosedImmersion c ∧
      c ≫ (stdOpen A n 0).ι ≫ toSpecBase A n = U.ι ≫ f := by sorry
