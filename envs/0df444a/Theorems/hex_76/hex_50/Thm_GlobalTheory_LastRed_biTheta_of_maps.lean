-- Prove2me | Theorems.hex_76.hex_50.Thm_GlobalTheory_LastRed_biTheta_of_maps
-- name    : GlobalTheory.LastRed.biTheta_of_maps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:55:26.056479+00:00
-- url     : https://prove2.me/theorems/7650d00a-8e58-5383-8335-22e50d534ef2
-- title:
--   Last Red: bi Theta of maps
-- statement:
--   The Last Red construction uses the bi Theta of maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastTwoStepsDoubleLiftPeriodEqIntegral.lean#L32-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastTwoStepsDoubleLiftPeriodEqIntegral.lean#L32-L91

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_24.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutesStatement
import Definitions.hex_5e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionMixedCoordsRankZero
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_be.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittHyperbolicRankZeroProjMulEmb
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_61.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegral
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_cd.hex_da.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_fp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LastRed
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.LastRed.biTheta_of_maps {ψ : AddChar (AF D.host.F) ℂ} {V₀ A S X T : HSp D} (a : WO A S →+ WO V₀ S) (b : WO S X →+ WO V₀ S)
    (p : WO S X →+ WO S T) (ca : Continuous a) (cb : Continuous b) (cp : Continuous p)
    (ra : ∀ γ, ∃ γ', a (ratW S A γ) = ratW S V₀ γ') (rb : ∀ γ, ∃ γ', b (ratW X S γ) = ratW S V₀ γ')
    (rp : ∀ γ, ∃ γ', p (ratW X S γ) = ratW T S γ')
    (fa : ∀ x : WO A S, x.map (finPart D) = 0 → (a x).map (finPart D) = 0)
    (fb : ∀ x : WO S X, x.map (finPart D) = 0 → (b x).map (finPart D) = 0)
    (fp : ∀ x : WO S X, x.map (finPart D) = 0 → (p x).map (finPart D) = 0)
    (ia : ∀ x : WO A S, x.map (infPart D) = 0 → (a x).map (infPart D) = 0)
    (ib : ∀ x : WO S X, x.map (infPart D) = 0 → (b x).map (infPart D) = 0)
    (ip : ∀ x : WO S X, x.map (infPart D) = 0 → (p x).map (infPart D) = 0)
    (hs : ∀ u v u' v', symplOH S T (p v) (p v') + symplOH V₀ S (a u + b v) (a u' + b v') =
      symplOH A S u u' + symplOH S X v v')
    {Ξ : WO V₀ S → ℂ} {Φ : WO S T → ℂ} (hΞ : IsThetaFunO ψ V₀ S Ξ) (hΦ : IsThetaFunO ψ S T Φ) :
    IsBiTheta ψ A S X fun u v => Φ (p v) * Ξ (a u + b v) := by sorry
