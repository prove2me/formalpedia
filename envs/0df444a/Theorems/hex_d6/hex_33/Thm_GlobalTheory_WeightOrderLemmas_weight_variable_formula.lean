-- Prove2me | Theorems.hex_d6.hex_33.Thm_GlobalTheory_WeightOrderLemmas_weight_variable_formula
-- name    : GlobalTheory.WeightOrderLemmas.weight_variable_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:46:17.093036+00:00
-- url     : https://prove2.me/theorems/d633021b-f2b3-58e7-9bde-b918278ab6aa
-- title:
--   Weight Order Lemmas: weight variable formula
-- statement:
--   The Weight Order Lemmas construction uses the weight variable formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1211-L1216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1211-L1216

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
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.weight_variable_formula (t : Ix) (i : Fin p) (b : Fin n) :
    (wt (((t, Sum.inl i), b) : Lt Ix p q n) : ℤ) = n ^ 2 + 2 * b * i - b ^ 2 := by sorry
