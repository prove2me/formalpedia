-- Prove2me | Theorems.hex_b8.hex_7f.Thm_GlobalTheory_ArcQ_recordAt_of_isArcFr
-- name    : GlobalTheory.ArcQ.recordAt_of_isArcFr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:31.528944+00:00
-- url     : https://prove2.me/theorems/b87f1aea-36d0-5015-a928-2de0747a9498
-- title:
--   Arc Q: record At of is Arc Fr
-- statement:
--   The Arc Q construction uses the record At of is Arc Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RecordAtOfIsArcFr.lean#L122-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RecordAtOfIsArcFr.lean#L122-L222

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChangeStatement
import Definitions.hex_77.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointIntegralOpenDiscStatement
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Definitions.hex_e0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFactorOfMemRange
import Definitions.hex_0f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecordAtOfIsArcFr
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
set_option maxHeartbeats 1600000

theorem GlobalTheory.ArcQ.recordAt_of_isArcFr : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), GlobalTheory.Reg.EvLaws Xo c → ∀ (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra c.F K₁] (d : ArcDatum Xo c K₁) (w : HeightOneSpectrum (𝓞 K₁)) (Z : FinSite K₁ w) (Dv : DvrFrame d w Z) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (b : O →+* Dv.Tv.V) (aw : ArcIn Dw l β Dv.Tv.V b) (χ : Sp (PowerSeries Dv.Tv.V) ⟶ Y.X) (W : Wit Y aw χ) (ρ : (E →+* ℂ) → (𝓞 E →+* Dv.Tv.V)) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt aw.D₀ (epsR Dv.Tv.V)) (th : aw.D₀.P.L.Sec) (y₀ : FrPt Xo c (ArcSR Dw Dv.Tv.V Dv.ϖ)) (la : HeightOneSpectrum (𝓞 c.F)) (eL : ℕ), SiteAlg Z Dv.Tv Dv.ιT → OverLa la Dv.Tv.V (Dv.io.comp (algebraMap c.F K₁)) eL → (∀ τ x, algebraMap Dv.Tv.V Dv.Tv.Fr (ρ τ x) = Dv.io (algebraMap c.F K₁ (embK c τ x))) → (∀ (x : c.F) (v : Dv.Tv.V) (n : ℕ), (Dv.io.comp (algebraMap c.F K₁)) x * algebraMap Dv.Tv.V Dv.Tv.Fr Dv.ϖ ^ n = algebraMap Dv.Tv.V Dv.Tv.Fr v → algebraMap c.F (ArcSR Dw Dv.Tv.V Dv.ϖ) x * arcιR Dw Dv.Tv.V Dv.ϖ (PowerSeries.C (R := Dv.Tv.V) Dv.ϖ) ^ n = arcιR Dw Dv.Tv.V Dv.ϖ (PowerSeries.C (R := Dv.Tv.V) v)) → PushInvertible Y.t.G Y.t.PP.L → ArcBasis W ρ e → ThNZ th → Mono Y.j → IsArcFr W e th (arcιR Dw Dv.Tv.V Dv.ϖ) y₀ → FrChg (letMR Dw Dv.Tv.V Dv.ϖ) 1 y₀ Dv.yR → ∀ a n, RecordAt Dv (intAt Xo c a n la) := by sorry
