-- Prove2me | Theorems.hex_9e.hex_c6.Thm_CompanionTheory_RgDs_K_rr_op_mul
-- name    : CompanionTheory.RgDs.K.rr_op_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:00:18.168167+00:00
-- url     : https://prove2.me/theorems/9ec67554-c624-5923-a9aa-3a66ed1df6bd
-- title:
--   K: rr op mul
-- statement:
--   The K construction uses the rr op mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/RhoRepresentations/RhoRep.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/RhoRepresentations/RhoRep.lean#L43-L45

import Definitions.hex_78.hex_d9.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_EquivariantSections_EquivSection
import Definitions.hex_e8.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_RhoRepresentations_RhoRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.K
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem CompanionTheory.RgDs.K.rr_op_mul {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (k k' : KG ε) (v : T.V) :
    T.op (k * k') v = T.op k (T.op k' v) := by sorry
