-- Prove2me | Theorems.hex_6e.hex_23.Thm_GlobalTheory_DownApprox_thetaKernel_le_sobolev_mul_height_source
-- name    : GlobalTheory.DownApprox.thetaKernel_le_sobolev_mul_height_source
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:31.860903+00:00
-- url     : https://prove2.me/theorems/6e238384-24ed-5181-83be-51a21d153438
-- title:
--   Down Approx: theta Kernel le sobolev mul height source
-- statement:
--   The Down Approx construction uses the theta Kernel le sobolev mul height source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftDiagonalRapidDecay.lean#L53-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftDiagonalRapidDecay.lean#L53-L78

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_20.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftLowerTowerVanishing
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspRapidDecayOfSobolev
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_9d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalRapidDecay
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_cd.hex_93.Thm_GlobalTheory_FockAnalytic_OneStep_neg
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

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
noncomputable section
open GlobalTheory GlobalTheory.DownApprox
open GlobalTheory.Grid GlobalTheory.ChainFr
open scoped ENNReal
variable {D : D7}

theorem GlobalTheory.DownApprox.thetaKernel_le_sobolev_mul_height_source {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hθ : IsInfFam θ) {S T : HSp D}
    {χS χT : (AE D)ˣ →* Circle} {ω : WRep S T} (hω : IsWeil ψ true S T χS χT ω) (μ : Measure (WO (neg S) T))
    (𝓓 : Set (WO (neg S) T)) (hμ : IsCovolOne (ratL T (neg S)) μ 𝓓) (U : AddSubgroup (WO (neg S) T))
    (hU : IsOpen (U : Set (WO (neg S) T))) :
    ∃ (d A : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ f ∈ GlobalTheory.Size.thetaLevel ψ (neg S) T U, ∀ (g : GA D S) (h : GA D T),
      ‖thetaKO ω g h f‖ ≤ K * (GlobalTheory.Size.sobO ψ θ μ 𝓓 d f).toReal * GlobalTheory.Grow.quotHeight S g ^ A * GlobalTheory.Grow.height T h ^ A := by sorry
