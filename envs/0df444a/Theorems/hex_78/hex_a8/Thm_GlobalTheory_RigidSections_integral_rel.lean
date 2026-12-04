-- Prove2me | Theorems.hex_78.hex_a8.Thm_GlobalTheory_RigidSections_integral_rel
-- name    : GlobalTheory.RigidSections.integral_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:02:29.872786+00:00
-- url     : https://prove2.me/theorems/78a80809-cac4-5cde-820f-fd6d292bdc2e
-- title:
--   Rigid Sections: integral rel
-- statement:
--   The Rigid Sections construction uses the integral rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IntegralSectionsCorrespond.lean#L168-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IntegralSectionsCorrespond.lean#L168-L212

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} (hD : IsPullDeg (RingHom.id R) D D')
variable (F : Type) [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.RigidSections.integral_rel {k : ℕ} {s' : ∀ x : D'.X, LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F x) (DegPre.famε k))}
    {s : ∀ x : D.X, LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F x) (DegPre.famε k))} (hs : FamRel hD F s' s)
    {r r' : R} {f : ∀ α, D.SecB k α} {f' : ∀ α, D'.SecB k α}
    (hf : ∀ α, GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) (s α) (D.famφB α) (DegPre.famε k) (f α)
      (DegPre.prB D F).left (scal (DegPre.BF D F).hom r))
    (hf' : ∀ α, GeneratorPullback.SecScal D'.P.L (DegPre.famφ D' F α) (DegPre.famε k) (s' α) (D'.famφB α) (DegPre.famε k) (f' α)
      (DegPre.prB D' F).left (scal (DegPre.BF D' F).hom r')) (x : D'.X) :
    IsSecPull hD.w (D'.famφB x) (D.famφB (hD.xe x)) (DegPre.famε k) (prA hD)
      (SecOps.secScale (scal D'.P.A.hom r) (f' x)) (SecOps.secScale (scal D.P.A.hom r') (f (hD.xe x))) := by sorry
