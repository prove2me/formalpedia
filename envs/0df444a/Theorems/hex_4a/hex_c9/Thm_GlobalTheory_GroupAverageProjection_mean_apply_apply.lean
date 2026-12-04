-- Prove2me | Theorems.hex_4a.hex_c9.Thm_GlobalTheory_GroupAverageProjection_mean_apply_apply
-- name    : GlobalTheory.GroupAverageProjection.mean_apply_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:43:58.800512+00:00
-- url     : https://prove2.me/theorems/4ac97577-0e23-54be-8ce2-82af60b9942c
-- title:
--   Group Average Projection: mean apply apply
-- statement:
--   The Group Average Projection construction uses the mean apply apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L45-L51

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GroupAverageProjection
open GlobalTheory.PRep
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GroupAverageProjection.mean_apply_apply (τ : Representation ℂ H V) (N : Subgroup H) [N.Normal] [Fintype (H ⧸ N)] {v : V}
    (hv : ∀ n ∈ N, τ n v = v) (k : H) : mean τ N (τ k v) = mean τ N v := by sorry
