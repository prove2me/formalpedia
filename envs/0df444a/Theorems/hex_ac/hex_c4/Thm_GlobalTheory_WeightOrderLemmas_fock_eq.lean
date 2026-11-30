-- Prove2me | Theorems.hex_ac.hex_c4.Thm_GlobalTheory_WeightOrderLemmas_fock_eq
-- name    : GlobalTheory.WeightOrderLemmas.fock_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:46:06.845704+00:00
-- url     : https://prove2.me/theorems/acc44f06-15e2-51b7-bdf9-838729882593
-- title:
--   Weight Order Lemmas: fock eq
-- statement:
--   The Weight Order Lemmas construction uses the fock eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L192-L196

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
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
variable {σ : Type} [Fintype σ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.fock_eq (f g : MvPolynomial σ K) :
    fock σ K f g = ∑ m ∈ f.support, coeff m f * (fac m * coeff m g) := by sorry
