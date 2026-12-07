-- Prove2me | Theorems.hex_a8.hex_1b.Thm_GlobalTheory_KAvgApprox_rapidDec_avg_famSpan
-- name    : GlobalTheory.KAvgApprox.rapidDec_avg_famSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:05:46.874157+00:00
-- url     : https://prove2.me/theorems/a81b8ca3-d9f4-595a-93a7-24105c8fc623
-- title:
--   KAvg Approx: rapid Dec avg fam Span
-- statement:
--   The KAvg Approx construction uses the rapid Dec avg fam Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKFiniteIteratedCompactAverageApprox.lean#L333-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKFiniteIteratedCompactAverageApprox.lean#L333-L348

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobZeroNeTop
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactCoverIffRapidDecOne
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKFiniteIteratedCompactAverageApprox
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.Grow GlobalTheory.Size
open scoped ENNReal Topology Matrix
open GlobalTheory GlobalTheory.KAvgApprox
open Formalism.REAL GlobalTheory.TypeSum GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate GlobalTheory.RealAverage

theorem GlobalTheory.KAvgApprox.rapidDec_avg_famSpan {D : D7} {θ : InfFam D} (hθ : IsInfFam θ) {V : HSp D} {τ : D.what₂.Tau} {ε : Fin V.rank → Bool}
    {κ : KG ε → Matrix (Fin V.rank) (Fin V.rank) ℂ} (hκ : Continuous κ)
    (hU : ∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) {𝒟 : Set (GA D V → ℂ)}
    (h𝒟 : ∀ ψ ∈ 𝒟, RapidDec V ψ ∧ ψ ∈ SmFun θ V) {G : KG ε → GA D V → ℂ} (hG : G ∈ famSpan θ V τ κ 𝒟) :
    RapidDec V (fun x => ∫ k, G k x ∂(muK ε)) := by sorry
