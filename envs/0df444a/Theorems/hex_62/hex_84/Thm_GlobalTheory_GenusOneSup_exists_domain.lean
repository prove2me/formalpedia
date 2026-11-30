-- Prove2me | Theorems.hex_62.hex_84.Thm_GlobalTheory_GenusOneSup_exists_domain
-- name    : GlobalTheory.GenusOneSup.exists_domain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:40:58.01838+00:00
-- url     : https://prove2.me/theorems/6284a855-d888-572c-8988-e9533df5eb1a
-- title:
--   Genus One Sup: exists domain
-- statement:
--   The Genus One Sup construction uses the exists domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarValueLeMeanSquareGenusOne.lean#L43-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarValueLeMeanSquareGenusOne.lean#L43-L63

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_5a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarValueLeMeanSquareGenusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GenusOneSup

theorem GlobalTheory.GenusOneSup.exists_domain {w₁ w₂ : ℂ} (hli : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ F : Set ℂ, IsAddFundamentalDomain (AddSubgroup.closure ({w₁, w₂} : Set ℂ)) F volume ∧
      Bornology.IsBounded F ∧ 0 < |((starRingEnd ℂ) w₁ * w₂).im| ∧
      volume F = ENNReal.ofReal |((starRingEnd ℂ) w₁ * w₂).im| := by sorry
