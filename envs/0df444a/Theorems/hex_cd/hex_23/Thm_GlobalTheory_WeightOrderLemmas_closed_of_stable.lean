-- Prove2me | Theorems.hex_cd.hex_23.Thm_GlobalTheory_WeightOrderLemmas_closed_of_stable
-- name    : GlobalTheory.WeightOrderLemmas.closed_of_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:30.023844+00:00
-- url     : https://prove2.me/theorems/cd23a2f7-fc53-5f4e-ad67-7bcd9d39d5cd
-- title:
--   Weight Order Lemmas: closed of stable
-- statement:
--   The Weight Order Lemmas construction uses the closed of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L608-L655
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L608-L655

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
open Formalism.GradedWeylDivisibility
variable {n : ℕ}

theorem GlobalTheory.WeightOrderLemmas.closed_of_stable (M : Submodule ℚ (MvPolynomial (Fin n × Fin n) ℚ))
    (h : ∀ g : GL (Fin n) ℚ, ∀ f ∈ M, rowAct ℚ (g : Matrix (Fin n) (Fin n) ℚ) f ∈ M) : RowDivClosed M := by sorry
