-- Prove2me | Theorems.hex_92.hex_d1.Thm_GlobalTheory_WeightOrderLemmas_div_ideal
-- name    : GlobalTheory.WeightOrderLemmas.div_ideal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:09.806838+00:00
-- url     : https://prove2.me/theorems/92d19796-2f99-50ea-aeca-a8d8ce153c87
-- title:
--   Weight Order Lemmas: div ideal
-- statement:
--   The Weight Order Lemmas construction uses the div ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L69-L75

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ : Type}
variable {K : Type} [Field K] (m : MonomialOrder.{0,0} σ)

theorem GlobalTheory.WeightOrderLemmas.div_ideal {ι : Type} (f : ι → MvPolynomial σ K) (hf : ∀ i, f i ≠ 0) (S : Set ι) (g : MvPolynomial σ K) :
    ∃ s, g - s ∈ Ideal.span (f '' S) ∧ (s ≠ 0 → ∀ i ∈ S, ¬ m.degree (f i) ≤ m.degree s) := by sorry
