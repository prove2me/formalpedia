-- Prove2me | Theorems.hex_62.hex_ab.Thm_GlobalTheory_WeightOrderLemmas_le_of_le_add_disj
-- name    : GlobalTheory.WeightOrderLemmas.le_of_le_add_disj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:46:07.701991+00:00
-- url     : https://prove2.me/theorems/62ab2a3b-b108-5b64-bcd6-a7cbfa4a1c4d
-- title:
--   Weight Order Lemmas: le of le add disj
-- statement:
--   The Weight Order Lemmas construction uses the le of le add disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L62-L67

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

theorem GlobalTheory.WeightOrderLemmas.le_of_le_add_disj {a s d : σ →₀ ℕ} (h : a ≤ s + d) (hd : ∀ v, a v = 0 ∨ d v = 0) : a ≤ s := by sorry
