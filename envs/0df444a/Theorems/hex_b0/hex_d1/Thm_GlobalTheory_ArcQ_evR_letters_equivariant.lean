-- Prove2me | Theorems.hex_b0.hex_d1.Thm_GlobalTheory_ArcQ_evR_letters_equivariant
-- name    : GlobalTheory.ArcQ.evR_letters_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:16.36663+00:00
-- url     : https://prove2.me/theorems/b0d1c170-93ae-5f38-8a15-c57e37e16530
-- title:
--   Arc Q: ev R letters equivariant
-- statement:
--   The Arc Q construction uses the ev R letters equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcFramedPointValueIsHomogeneousLetters.lean#L28-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcFramedPointValueIsHomogeneousLetters.lean#L28-L91

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsHomogeneousOfEquivariant
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Definitions.hex_0c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointValueIsHomogeneousLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ArcQ.evR_letters_equivariant (h1 : Out.Laws) (h2 : Out.Laws2) (hev : GlobalTheory.Reg.EvLaws Xo c)
    {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} (hY : Mono Y.j)
    {K₁ : Type} [Field K₁] [Algebra c.F K₁] [Algebra c.F (ArcS Dw K₁)] {b₀ : O →+* K₁} {A : ArcIn Dw l β K₁ b₀}
    {χ : Sp (PowerSeries K₁) ⟶ Y.X} (W : Wit Y A χ)
    (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt A.D₀ (epsR K₁)) (th : A.D₀.P.L.Sec) (hth : ThNZ th)
    (ζ : K₁) (y₀ yF : FrPt Xo c (ArcS Dw K₁)) (hy₀ : IsArcFr W e th (arcι Dw K₁) y₀)
    (hchg : FrChg (letM Dw K₁) (cst Dw ζ) y₀ yF)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (F : Rul Xo c) (hF : F ∈ sec Xo c a n)
    (T : Type) [Field T] (φ ψ : ArcS Dw K₁ →+* T) (b : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) T)
    (hφψ : ∀ g : LaurentSeries K₁, φ (algebraMap (MvPolynomial (ArcLt Dw) (LaurentSeries K₁)) _ (MvPolynomial.C g)) =
      ψ (algebraMap (MvPolynomial (ArcLt Dw) (LaurentSeries K₁)) _ (MvPolynomial.C g)))
    (hb : ∀ τ i j, i < j → b τ i j = 0)
    (hX : ∀ τ i k, ψ (arcX Dw K₁ τ i k) = ∑ j, b τ i j * φ (arcX Dw K₁ τ j k)) :
    ψ (evR Xo c F yF) = (∏ τ, ∏ i, b τ i i ^ a (τ, (i : ℕ))) * φ (evR Xo c F yF) := by sorry
