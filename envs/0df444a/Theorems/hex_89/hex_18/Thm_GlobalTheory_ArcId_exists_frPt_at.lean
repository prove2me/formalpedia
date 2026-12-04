-- Prove2me | Theorems.hex_89.hex_18.Thm_GlobalTheory_ArcId_exists_frPt_at
-- name    : GlobalTheory.ArcId.exists_frPt_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:05.710537+00:00
-- url     : https://prove2.me/theorems/89182736-2f28-544d-b1cd-9a407026bacb
-- title:
--   Arc Id: exists fr Pt at
-- statement:
--   The Arc Id construction uses the exists fr Pt at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDatumSectionValueCoeffEqFourierJacobi.lean#L138-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDatumSectionValueCoeffEqFourierJacobi.lean#L138-L197

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_0c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointValueIsHomogeneousLetters
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_ef.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangularStatement
import Definitions.hex_9d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScalingStatement
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChangeStatement
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFrameChangeByConstantsStatement
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_7b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFramedPointOfArcBaseChangeStatement
import Definitions.hex_b2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnfStatement
import Definitions.hex_eb.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangentStatement
import Definitions.hex_a3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LaurentCoeffSectionValueArcEqFourierJacobiStatement
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d2.hex_b0.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_FirstMinimumRankZero
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_4d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumSectionValueCoeffEqFourierJacobi
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ArcId.exists_frPt_at (h1 : Out.Laws) (h2 : Out.Laws2) (hev : GlobalTheory.Reg.EvLaws Xo c)
    {K₁ : Type} [Field K₁] [Algebra c.F K₁] (d : ArcDatum Xo c K₁) (ι : K₁ →+* ℂ) [Algebra c.F ℂ⸨X⸩]
    (halg : ∀ x : c.F, algebraMap c.F ℂ⸨X⸩ x = cstL (ι (algebraMap c.F K₁ x)))
    {ζ : K₁} {e₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt (d.a.restrict (c.V d.Wp).subtype).D₀ (epsR K₁)}
    {y₀ : FrPt Xo c (ArcS Dw K₁)} (hy₀ : IsArcFr d.W e₀ d.th (arcι Dw K₁) y₀)
    (hc : FrChg (letM Dw K₁) (cst Dw ζ) y₀ d.yF) (hth : ThNZ d.th)
    {b' : c.V d.Wp →+* ℂ} {a₁ : ArcIn Dw l (c.V d.Wp).subtype ℂ b'}
    {p : Out.IsPullDeg ι (d.a.restrict (c.V d.Wp).subtype).D₀ a₁.D₀}
    {W₁ : Wit d.Y a₁ (spMap (PowerSeries.map ι) ≫ d.χ)} (hp : InBC ι (d.a.restrict (c.V d.Wp).subtype) a₁ p)
    (hW : WitBC ι p d.W W₁) {e₁ e₂ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a₁.D₀ (epsR ℂ)} {th₁ : a₁.D₀.P.L.Sec}
    (he : ∀ τ k, LetBC p (e₀ τ k) (e₁ τ k)) (ht : ThBC p d.th th₁) (hth₁ : ThNZ th₁)
    {x : ArcLt Dw → ℂ} (hx : InvBl x) (he₂ : ∀ τ i, GtComb (fun k => x ⟨τ, (i, k)⟩) (e₁ τ) (e₂ τ i))
    (a' : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    ι ζ ≠ 0 ∧ ∃ y : FrPt Xo c ℂ⸨X⸩, IsArcFr W₁ e₂ th₁ (HahnSeries.ofPowerSeries ℤ ℂ) y ∧
      ∀ F ∈ sec Xo c a' n, ajAt d ι F x = ι ζ ^ n * (evR Xo c F y).coeff d.jj := by sorry
