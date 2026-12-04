-- Prove2me | Theorems.hex_af.hex_09.Thm_GlobalTheory_GroupAverageProjection_sum_out_comp
-- name    : GlobalTheory.GroupAverageProjection.sum_out_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:37:26.690202+00:00
-- url     : https://prove2.me/theorems/af098147-393a-570a-a1e6-d5cfe130d382
-- title:
--   Group Average Projection: sum out comp
-- statement:
--   The Group Average Projection construction uses the sum out comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L17-L25

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.GroupAverageProjection.sum_out_comp (N : Subgroup H) [Fintype (H ⧸ N)] (f : H → V) (hf : ∀ k, ∀ n ∈ N, f (k * n) = f k)
    (φ : H → H) (σ : H ⧸ N ≃ H ⧸ N) (hσ : ∀ k : H, σ (k : H ⧸ N) = (φ k : H ⧸ N)) :
    ∑ q : H ⧸ N, f (φ q.out) = ∑ q : H ⧸ N, f q.out := by sorry
