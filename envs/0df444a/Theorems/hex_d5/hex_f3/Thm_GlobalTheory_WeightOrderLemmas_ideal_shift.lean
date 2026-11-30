-- Prove2me | Theorems.hex_d5.hex_f3.Thm_GlobalTheory_WeightOrderLemmas_ideal_shift
-- name    : GlobalTheory.WeightOrderLemmas.ideal_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:58.889058+00:00
-- url     : https://prove2.me/theorems/d5f3adb5-f4fc-5cc0-9328-125a02b02450
-- title:
--   Weight Order Lemmas: ideal shift
-- statement:
--   The Weight Order Lemmas construction uses the ideal shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1040-L1060
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1040-L1060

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.ideal_shift (t : Ix) (c : K) {P : MvPolynomial (Lt Ix p q n) K} (hP : P ∈ II Ix p q n K) :
    (∀ u u' : Fin p, shift (t, Sum.inl u) (t, Sum.inl u') c P ∈ II Ix p q n K) ∧
    (∀ u u' : Fin q, shift (t, Sum.inr u) (t, Sum.inr u') c P ∈ II Ix p q n K) := by sorry
