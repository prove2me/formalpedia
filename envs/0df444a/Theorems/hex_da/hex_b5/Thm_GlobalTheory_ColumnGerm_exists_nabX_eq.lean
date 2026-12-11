-- Prove2me | Theorems.hex_da.hex_b5.Thm_GlobalTheory_ColumnGerm_exists_nabX_eq
-- name    : GlobalTheory.ColumnGerm.exists_nabX_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T15:44:01.427343+00:00
-- url     : https://prove2.me/theorems/dab500d9-ae0e-5d9f-8439-ade179907c6e
-- title:
--   Column Germ: exists nab X eq
-- statement:
--   The Column Germ construction uses the exists nab X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralGermOnCopiesSameValue.lean#L47-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralGermOnCopiesSameValue.lean#L47-L86

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Definitions.hex_e2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmSumIntegralAdditiveStatement
import Definitions.hex_16.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActionLinearLogCoordinatesIntegralStatement
import Definitions.hex_2a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIntegralUnitsSubgroupExpHomProofStatement
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinearStatement
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnitStatement
import Definitions.hex_e0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeHermitianCombinationOfStepsStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProofStatement
import Definitions.hex_28.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionIntegralPointOfStepsStatement
import Definitions.hex_c1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitIsotropicFrameIntegralOfStepsStatement
import Definitions.hex_4a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeIdempotentApproximationsDVRProofStatement
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitEntriesMatrixInverseClosedProof
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationEqPartialLogCoordsProofStatement
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstCoeffOperatorLinearSubstitutionProofStatement
import Definitions.hex_b0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionLieAlgebraOfPrimeIdempotentApproxStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaOperatorFrameSeriesOfStepsStatement
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionIntegralOfLimitStepsStatement
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRetractionOfLimitStepsStatement
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnCopiesSameValue
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColumnGerm
open NumberField MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns GlobalTheory.IsoTriv

theorem GlobalTheory.ColumnGerm.exists_nabX_eq (hN : NabSt) (hI : InclSt) (hR : RetrSt) (hU : UnitSt) (hF : FrameSt)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
    {c : Coeff l} [StarRing (𝓞 E)] (hs : ∀ a : 𝓞 E, star a = H.bar a)
    {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (Ch : IntegralChartA3 Xo c T io y)
    {p : ℕ} [Fact p.Prime] (X : ValExt T p) (cx : Lt1 Dw → ℕ) {n : ℕ} (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → T.V)
    (hB : IsCols c T io p cx B) (k : ℕ) (f : MvPowerSeries (Σ _ : Col cx, Fin (chD Ch.ch)) X.C)
    (hf : MvIsInt (vX_vp X) f) :
    ∃ g : PS X.C n (chD Ch.ch), MvIsInt (vX_vp X) g ∧
      nabX Ch X cx B k g = derivAt0 (polyH X.C cx) (subst (expH Ch X cx) f) := by sorry
