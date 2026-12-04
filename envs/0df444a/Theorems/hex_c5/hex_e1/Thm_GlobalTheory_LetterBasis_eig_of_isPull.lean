-- Prove2me | Theorems.hex_c5.hex_e1.Thm_GlobalTheory_LetterBasis_eig_of_isPull
-- name    : GlobalTheory.LetterBasis.eig_of_isPull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:01.155384+00:00
-- url     : https://prove2.me/theorems/c5e11592-6bb6-52bb-9add-0df7c12518ed
-- title:
--   Letter Basis: eig of is Pull
-- statement:
--   The Letter Basis construction uses the eig of is Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmLettersIsLieBasisAlongArc.lean#L137-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmLettersIsLieBasisAlongArc.lean#L137-L155

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterBasis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open Matrix GlobalTheory.LieEigen GlobalTheory.ConstBasis GlobalTheory.Serre
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] {b : O →+* A}
  {a : ArcIn Dw l β A b} {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ) (hG : Out.GlobalFnsSt)

theorem GlobalTheory.LetterBasis.eig_of_isPull {ν : Out.GtPt a.D₀ (epsR A)} {v : epsR (PowerSeries A) ⟶ W.t.G} (hv : LieImg W ν v) (x : 𝓞 E)
    (r : A) (p : letI := H.starRing;
      Out.GtPt.IsPull (GrpTangent.epsScale r).left ν (TorusModel.smulPt hG a.oa x ν)) :
    (v ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) r)) ≫ v.left := by sorry
