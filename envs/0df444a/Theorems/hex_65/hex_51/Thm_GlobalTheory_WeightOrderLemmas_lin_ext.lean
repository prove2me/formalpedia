-- Prove2me | Theorems.hex_65.hex_51.Thm_GlobalTheory_WeightOrderLemmas_lin_ext
-- name    : GlobalTheory.WeightOrderLemmas.lin_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:20:54.016819+00:00
-- url     : https://prove2.me/theorems/6551f431-4111-5cec-9fe3-4411a1436b71
-- title:
--   Weight Order Lemmas: lin ext
-- statement:
--   The Weight Order Lemmas construction uses the lin ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L483-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L483-L488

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

theorem GlobalTheory.WeightOrderLemmas.lin_ext {M : Type} [AddCommGroup M] [Module K M] (F G : MvPolynomial (S × (Fin n × Fin n)) K →ₗ[K] M)
    (h : ∀ f : S → MvPolynomial (Fin n × Fin n) K, F (∏ s, blockEmb K s (f s)) = G (∏ s, blockEmb K s (f s))) :
    F = G := by sorry
