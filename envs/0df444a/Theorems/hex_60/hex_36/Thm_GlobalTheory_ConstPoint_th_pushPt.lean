-- Prove2me | Theorems.hex_60.hex_36.Thm_GlobalTheory_ConstPoint_th_pushPt
-- name    : GlobalTheory.ConstPoint.th_pushPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:02.322781+00:00
-- url     : https://prove2.me/theorems/6036c14b-a867-5723-8585-00df3e6c1743
-- title:
--   Const Point: th push Pt
-- statement:
--   The Const Point construction uses the th push Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsGtPtGenRelRField.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsGtPtGenRelRField.lean#L23-L37

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}

theorem GlobalTheory.ConstPoint.th_pushPt (hG : GlobalFnsSt) (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ)
    {w : LB.Iso D'.P.L (D.P.L.pull Φ)} (hw : PGen w) {T' : Over (Sp R')} {z : T'.left} {J J'}
    (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J') (a b c : T' ⟶ D'.P.A) :
    th D (T := Over.mk (T'.hom ≫ spMap f)) z J (pushPt gp.1.w a) (pushPt gp.1.w b) (pushPt gp.1.w c) =
      ConstFam.wVal w z J J' (a * b * c).left * (ConstFam.wVal w z J J' (a * b).left)⁻¹ *
        (ConstFam.wVal w z J J' (a * c).left)⁻¹ * (ConstFam.wVal w z J J' (b * c).left)⁻¹ *
        ConstFam.wVal w z J J' a.left * ConstFam.wVal w z J J' b.left * ConstFam.wVal w z J J' c.left *
        (ConstFam.wVal w z J J' (1 : T' ⟶ D'.P.A).left)⁻¹ * th D' z J' a b c := by sorry
