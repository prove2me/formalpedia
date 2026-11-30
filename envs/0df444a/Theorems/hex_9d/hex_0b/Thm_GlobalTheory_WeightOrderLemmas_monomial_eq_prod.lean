-- Prove2me | Theorems.hex_9d.hex_0b.Thm_GlobalTheory_WeightOrderLemmas_monomial_eq_prod
-- name    : GlobalTheory.WeightOrderLemmas.monomial_eq_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:26:51.15552+00:00
-- url     : https://prove2.me/theorems/9d0bee6e-8ef3-4754-8baa-e4d0ec5f9279
-- title:
--   Weight Order Lemmas: monomial eq prod
-- statement:
--   The Weight Order Lemmas construction uses the monomial eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L451-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L451-L456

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

theorem GlobalTheory.WeightOrderLemmas.monomial_eq_prod (m : S × (Fin n × Fin n) →₀ ℕ) :
    monomial m (1 : K) = ∏ s, blockEmb K s (monomial (part m s) (1 : K)) := by sorry
