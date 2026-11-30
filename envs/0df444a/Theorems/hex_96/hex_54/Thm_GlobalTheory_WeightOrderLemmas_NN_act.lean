-- Prove2me | Theorems.hex_96.hex_54.Thm_GlobalTheory_WeightOrderLemmas_NN_act
-- name    : GlobalTheory.WeightOrderLemmas.NN_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:27.656994+00:00
-- url     : https://prove2.me/theorems/9654633a-f400-517f-bd68-68d6c9bb488f
-- title:
--   Weight Order Lemmas: NN act
-- statement:
--   The Weight Order Lemmas construction uses the NN act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1428-L1438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1428-L1438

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.NN_act [CharZero K] (t : Ix) (a : Row Ix p q → ℕ) (g : GL (Fin n) K) (f : MvPolynomial (Fin n × Fin n) K)
    (hf : f ∈ NN h K t a) : rowAct K (g : Matrix (Fin n) (Fin n) K) f ∈ NN h K t a := by sorry
