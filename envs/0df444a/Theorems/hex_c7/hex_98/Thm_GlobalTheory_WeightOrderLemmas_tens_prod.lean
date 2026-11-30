-- Prove2me | Theorems.hex_c7.hex_98.Thm_GlobalTheory_WeightOrderLemmas_tens_prod
-- name    : GlobalTheory.WeightOrderLemmas.tens_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:26.540029+00:00
-- url     : https://prove2.me/theorems/c7982455-ee0c-5016-8b1f-46cab30d265f
-- title:
--   Weight Order Lemmas: tens prod
-- statement:
--   The Weight Order Lemmas construction uses the tens prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L468-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L468-L481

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

theorem GlobalTheory.WeightOrderLemmas.tens_prod (φ : S → Module.End K (MvPolynomial (Fin n × Fin n) K)) (f : S → MvPolynomial (Fin n × Fin n) K) :
    tens φ (∏ s, blockEmb K s (f s)) = ∏ s, blockEmb K s (φ s (f s)) := by sorry
