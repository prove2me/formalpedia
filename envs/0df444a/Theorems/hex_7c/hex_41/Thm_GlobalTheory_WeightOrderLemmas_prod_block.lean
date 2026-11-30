-- Prove2me | Theorems.hex_7c.hex_41.Thm_GlobalTheory_WeightOrderLemmas_prod_block
-- name    : GlobalTheory.WeightOrderLemmas.prod_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:27.23385+00:00
-- url     : https://prove2.me/theorems/7c41dfd5-5671-56c9-a381-638e6adee4bd
-- title:
--   Weight Order Lemmas: prod block
-- statement:
--   The Weight Order Lemmas construction uses the prod block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L835-L841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L835-L841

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
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
variable {K : Type} [Field K]
variable [DecidableEq Ix]
variable [Fintype Ix]

theorem GlobalTheory.WeightOrderLemmas.prod_block {A : Type} [CommMonoid A] (t : Ix) (c : Fin p ⊕ Fin q → A) (a : Row Ix p q → ℕ) :
    ∏ r : Row Ix p q, (if r.1 = t then c r.2 else 1) ^ a r =
      (∏ i, c (Sum.inl i) ^ a (t, Sum.inl i)) * ∏ j, c (Sum.inr j) ^ a (t, Sum.inr j) := by sorry
