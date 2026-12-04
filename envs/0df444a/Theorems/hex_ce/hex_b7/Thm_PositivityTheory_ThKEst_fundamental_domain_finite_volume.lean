-- Prove2me | Theorems.hex_ce.hex_b7.Thm_PositivityTheory_ThKEst_fundamental_domain_finite_volume
-- name    : PositivityTheory.ThKEst.fundamental_domain_finite_volume
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:13:25.034587+00:00
-- url     : https://prove2.me/theorems/ceb70371-92c8-5a7e-9264-b58f0b25363e
-- title:
--   Th KEst: fundamental domain finite volume
-- statement:
--   The Th KEst construction uses the fundamental domain finite volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FundamentalDomainFiniteVolume.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FundamentalDomainFiniteVolume.lean#L82-L91

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9c.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolume
import Definitions.hex_e5.hex_6e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FundamentalDomainFiniteVolume
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKEst.fundamental_domain_finite_volume (hσ : IsCMExt F E σ) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : HeckeCharacterZeroLocus.SiegelWeilU.IsHermND σ J)
    (S : Subgroup (GL (Fin n) (AE F E))) (hS : S = HeckeCharacterZeroLocus.SiegelWeilU.HR (AF F) σ J) :
    letI : MeasurableSpace S := borel S
    ∀ (μ : Measure S) (D : Set S), μ.IsHaarMeasure →
      IsFundamentalDomain ((Matrix.GeneralLinearGroup.map (inclR (F := F) (AF F))).range.subgroupOf S) D μ →
        μ D < ⊤ := by sorry
