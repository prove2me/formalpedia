-- Prove2me | Theorems.hex_d1.hex_5f.Thm_GlobalTheory_IsogenySum_continuous_thetaSectionPointwiseNormSq
-- name    : GlobalTheory.IsogenySum.continuous_thetaSectionPointwiseNormSq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T01:09:43.131053+00:00
-- url     : https://prove2.me/theorems/d15fd5e5-15ff-4baa-87f6-f571b71ba5db
-- title:
--   Isogeny Sum: continuous theta Section Pointwise Norm Sq
-- statement:
--   The Isogeny Sum construction uses the continuous theta Section Pointwise Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ContinuousThetaSectionPointwiseNormSq.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ContinuousThetaSectionPointwiseNormSq.lean#L210-L213

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_9d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FockTranslationLaws
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IntegrableOnFundamentalDomainOfContinuous
import Definitions.hex_93.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousThetaSectionPointwiseNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Complex ReciprocityTheory.ChartRestriction.G.I2 MeasureTheory
open GlobalTheory.IsogenySum
open FockTranslation
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.IsogenySum.continuous_thetaSectionPointwiseNormSq (Y : GT ι) {F : EuclideanSpace ℂ ι → ℂ} (hF : Continuous F) :
    Continuous (Y.ptN2 1 F) := by sorry
