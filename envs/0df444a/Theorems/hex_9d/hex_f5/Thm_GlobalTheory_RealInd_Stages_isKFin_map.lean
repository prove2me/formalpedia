-- Prove2me | Theorems.hex_9d.hex_f5.Thm_GlobalTheory_RealInd_Stages_isKFin_map
-- name    : GlobalTheory.RealInd.Stages.isKFin_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:04:08.552773+00:00
-- url     : https://prove2.me/theorems/9df53bcd-b2cc-5e37-97f8-217367594923
-- title:
--   Stages: is KFin map
-- statement:
--   The Stages construction uses the is KFin map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PositiveInducedModuleShift.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PositiveInducedModuleShift.lean#L33-L44

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_f0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsometryIntertwinesEnvelopingStatement
import Definitions.hex_ef.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RefineIsotropicFlagStatement
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusRefinedFlagStatement
import Definitions.hex_97.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviCommutesSplitTorusStatement
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusLeviSumVanishesStatement
import Definitions.hex_81.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviConjugatesUnipotentRefinedStatement
import Definitions.hex_3f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RefinedFlagHalfSumOfRootsStatement
import Definitions.hex_b8.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionInStagesRestrictionStatement
import Definitions.hex_39.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageFunctionContinuousStatement
import Definitions.hex_45.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionInStagesIntertwiningStatement
import Definitions.hex_ff.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageFunctionNormIntegralStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageParameterPairingShiftStatement
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages

theorem GlobalTheory.RealInd.Stages.isKFin_map {n : ℕ} (ε : Fin n → Bool) {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) (T : H' →ₗᵢ[ℂ] H)
    (hT : ∀ (g : UJ ε) (w : H'), T (ρ' (uMat g) w) = ρ (uMat g) (T w)) {v : H'} (hv : IsKFin ε ρ' v) :
    IsKFin ε ρ (T v) := by sorry
