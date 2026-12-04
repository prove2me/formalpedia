-- Prove2me | Theorems.hex_93.hex_23.Thm_P2M_GlobalTheory_ConstLin_comp_O__fccef906b04c
-- name    : P2M_GlobalTheory_ConstLin_comp_O__fccef906b04c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:42:16.626652+00:00
-- url     : https://prove2.me/theorems/932303dc-b21c-50ea-b4cc-2411bfc4ac8c
-- title:
--   P2 M Global Theory Const Lin comp O  fccef906b04c: P2 M Global Theory Const Lin comp O  fccef906b04c
-- statement:
--   The P2 M Global Theory Const Lin comp O  fccef906b04c construction uses the P2 M Global Theory Const Lin comp O  fccef906b04c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LieImgIffIsLieComb.lean#L118-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LieImgIffIsLieComb.lean#L118-L127

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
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

theorem P2M_GlobalTheory_ConstLin_comp_O__fccef906b04c {D : DegPre R} {T T' T'' : Over (Sp R)} (x : T'' ⟶ T') (r : T'' ⟶ T) (p : T' ⟶ D.P.A) (b : T ⟶ D.P.A)
    (hb : x ≫ p = r ≫ b) (χ : D.X) (k : Fin 4) :
    x.left ≫ D.Oφ p χ k = r.left ≫ DegPre.gtφT D T b χ k := by sorry

alias «GlobalTheory».«ConstLin».«comp_Oφ» := P2M_GlobalTheory_ConstLin_comp_O__fccef906b04c
