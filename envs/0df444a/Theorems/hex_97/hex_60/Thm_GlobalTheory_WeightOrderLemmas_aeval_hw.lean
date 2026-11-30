-- Prove2me | Theorems.hex_97.hex_60.Thm_GlobalTheory_WeightOrderLemmas_aeval_hw
-- name    : GlobalTheory.WeightOrderLemmas.aeval_hw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:22:18.685796+00:00
-- url     : https://prove2.me/theorems/97600a7c-045d-402a-9c44-4d980cd2e420
-- title:
--   Weight Order Lemmas: aeval hw
-- statement:
--   The Weight Order Lemmas construction uses the aeval hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1461-L1469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1461-L1469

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

theorem GlobalTheory.WeightOrderLemmas.aeval_hw {m : ℕ} (hm : m ≤ n) (ν : Fin m → ℕ) (z : Fin n × Fin m → K)
    (hz : ∀ v, z v = if (v.1 : ℕ) = v.2 then 1 else 0) : aeval z (hw K hm ν) = 1 := by sorry
