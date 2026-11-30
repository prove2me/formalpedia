-- Prove2me | Theorems.hex_58.hex_3e.Thm_GlobalTheory_ThickIso_cub_lam
-- name    : GlobalTheory.ThickIso.cub_lam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:46:56.746467+00:00
-- url     : https://prove2.me/theorems/583e566c-5423-4029-8154-dbdbfe103ce5
-- title:
--   Thick Iso: cub lam
-- statement:
--   The Thick Iso construction uses the cub lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L172-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L172-L203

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

theorem GlobalTheory.ThickIso.cub_lam (hG : GlobalFnsSt) {T : Over (Spec (CommRingCat.of R))} {z : T.left} {J J'} (hJ : Good D.P.L z J)
    (hJ' : Good D'.P.L z J') (a b c : T ⟶ D'.P.A) :
    cubV D.cub z J (a ≫ abHom hD) (b ≫ abHom hD) (c ≫ abHom hD) * lam hD z J J' (a * b) c =
      lam hD z J J' a c * lam hD z J J' b c * cubV D'.cub z J' a b c := by sorry
