-- Prove2me | Theorems.hex_71.hex_82.Thm_GlobalTheory_ThickIso_abHom_mul
-- name    : GlobalTheory.ThickIso.abHom_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:59:25.832325+00:00
-- url     : https://prove2.me/theorems/7182f5d8-4cfe-43f9-aff9-2cd86fdea79e
-- title:
--   Thick Iso: ab Hom mul
-- statement:
--   The Thick Iso construction uses the ab Hom mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L132-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L132-L149

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')

theorem GlobalTheory.ThickIso.abHom_mul {T : Over (Spec (CommRingCat.of R))} (x y : T ⟶ D'.P.A) :
    (x * y) ≫ abHom hD = (x ≫ abHom hD) * (y ≫ abHom hD) := by sorry
