-- Prove2me | Theorems.hex_6a.hex_24.Thm_P2M_GlobalTheory_ThickIso_prod_lam__77bebc5c0d33
-- name    : P2M_GlobalTheory_ThickIso_prod_lam__77bebc5c0d33
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:14.277677+00:00
-- url     : https://prove2.me/theorems/6a24861f-57c1-5ab0-bcd4-a6749cb11475
-- title:
--   P2 M Global Theory Thick Iso prod lam  77bebc5c0d33: P2 M Global Theory Thick Iso prod lam  77bebc5c0d33
-- statement:
--   The P2 M Global Theory Thick Iso prod lam  77bebc5c0d33 construction uses the P2 M Global Theory Thick Iso prod lam  77bebc5c0d33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L335-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean#L335-L337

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
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}

theorem P2M_GlobalTheory_ThickIso_prod_lam__77bebc5c0d33 {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (x' : T ⟶ thickObj R I e G') (χ : D'.X)
    (z : T.left) (J J') : ∏ k, om hD.w z J J' (x'.left ≫ D'.Oφ g'.pG χ k) ^ Oinvε k =
      lam hD (T := (Over.map (thick R I e)).obj T) z J J' (im g' x') (cP D' _ χ) := by sorry

alias «GlobalTheory».«ThickIso».«prod_lam'» := P2M_GlobalTheory_ThickIso_prod_lam__77bebc5c0d33
