-- Prove2me | Theorems.hex_6b.hex_5e.Thm_GlobalTheory_WeightOrderLemmas_NN_map
-- name    : GlobalTheory.WeightOrderLemmas.NN_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:32.926034+00:00
-- url     : https://prove2.me/theorems/6b5ea8cb-04dd-5f01-ac55-3c22174bcf45
-- title:
--   Weight Order Lemmas: NN map
-- statement:
--   The Weight Order Lemmas construction uses the NN map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1403-L1418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1403-L1418

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.WeightOrderLemmas.NN_map [Algebra ℚ K] (t : Ix) (a : Row Ix p q → ℕ) {f : MvPolynomial (Fin n × Fin n) ℚ} (hf : f ∈ NN h ℚ t a) :
    map (algebraMap ℚ K) f ∈ NN h K t a := by sorry
