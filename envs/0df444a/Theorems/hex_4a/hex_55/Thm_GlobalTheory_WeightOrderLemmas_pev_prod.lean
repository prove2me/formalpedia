-- Prove2me | Theorems.hex_4a.hex_55.Thm_GlobalTheory_WeightOrderLemmas_pev_prod
-- name    : GlobalTheory.WeightOrderLemmas.pev_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:37:12.370208+00:00
-- url     : https://prove2.me/theorems/4a552632-6f94-5147-bad7-c578f1876143
-- title:
--   Weight Order Lemmas: pev prod
-- statement:
--   The Weight Order Lemmas construction uses the pev prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L507-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L507-L511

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

theorem GlobalTheory.WeightOrderLemmas.pev_prod (t : S) (z : S × (Fin n × Fin n) → K) (f : S → MvPolynomial (Fin n × Fin n) K) :
    pev t z (∏ s, blockEmb K s (f s)) = (∏ s ∈ Finset.univ.erase t, eval (fun v => z (s, v)) (f s)) • f t := by sorry
