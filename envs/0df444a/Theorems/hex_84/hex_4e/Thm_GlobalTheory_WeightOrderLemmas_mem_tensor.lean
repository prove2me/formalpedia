-- Prove2me | Theorems.hex_84.hex_4e.Thm_GlobalTheory_WeightOrderLemmas_mem_tensor
-- name    : GlobalTheory.WeightOrderLemmas.mem_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:20:49.638875+00:00
-- url     : https://prove2.me/theorems/844e5f22-9ff2-5aa3-a726-fb9a67fc27ad
-- title:
--   Weight Order Lemmas: mem tensor
-- statement:
--   The Weight Order Lemmas construction uses the mem tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L527-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L527-L575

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
variable {K : Type} [Field K] {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}

theorem GlobalTheory.WeightOrderLemmas.mem_tensor [Infinite K] (V : S → Submodule K (MvPolynomial (Fin n × Fin n) K))
    (G : MvPolynomial (S × (Fin n × Fin n)) K) (h : ∀ t z, pev t z G ∈ V t) : G ∈ tensorLat K K V := by sorry
