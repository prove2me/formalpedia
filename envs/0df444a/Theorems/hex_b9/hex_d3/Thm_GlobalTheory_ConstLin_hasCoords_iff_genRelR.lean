-- Prove2me | Theorems.hex_b9.hex_d3.Thm_GlobalTheory_ConstLin_hasCoords_iff_genRelR
-- name    : GlobalTheory.ConstLin.hasCoords_iff_genRelR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:44:48.700306+00:00
-- url     : https://prove2.me/theorems/b9d32b9b-00ee-53ad-93b1-c5f12b47db7a
-- title:
--   Const Lin: has Coords iff gen Rel R
-- statement:
--   The Const Lin construction uses the has Coords iff gen Rel R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LieImgIffIsLieComb.lean#L129-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LieImgIffIsLieComb.lean#L129-L181

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory GlobalTheory.ConstLin
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D₀ : DegPre R}
  {I : Ideal R'} {D : DegData R' I} {A : PolAV (Spec (CommRingCat.of (FractionRing R')))}
  {G : Over (Spec (CommRingCat.of R'))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {Φ : D.toPre.P.A.left ⟶ D₀.P.A.left}

theorem GlobalTheory.ConstLin.hasCoords_iff_genRelR (gp : IsGrpPullback D.toPre.P.A D₀.P.A (spMap f) Φ)
    {w : LB.Iso D.toPre.P.L (D₀.P.L.pull Φ)} (hw : w.IsGen) (e : D₀.X ≃ D.toPre.X)
    {T : Over (Sp R)} {T' : Over (Sp R')} {h : T'.left ⟶ T.left} {g₀ : GtPt D₀ T} {g : GtPt D.toPre T'}
    (H : Thru w e.symm h g₀ g) (n : ℕ) {S : Type} [CommRing S] [IsLocalRing S] (r : Sp S ⟶ T'.left)
    (y : Sp S ⟶ (thickObj R' I n G).left) (hy : y ≫ (fstG I n G).left ≫ G.hom = r ≫ T'.hom) :
    FormalPoint.HasCoords U n g r y ↔
      ∀ x, GenRelR w (LB.pullGen _ _ _ ((U.gt n).t (e x)) y) (LB.pullGen _ _ _ (g₀.s x) (r ≫ h)) := by sorry
