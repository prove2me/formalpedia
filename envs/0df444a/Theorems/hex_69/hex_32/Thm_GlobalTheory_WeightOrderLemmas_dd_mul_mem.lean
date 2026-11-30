-- Prove2me | Theorems.hex_69.hex_32.Thm_GlobalTheory_WeightOrderLemmas_dd_mul_mem
-- name    : GlobalTheory.WeightOrderLemmas.dd_mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:02.9268+00:00
-- url     : https://prove2.me/theorems/693269c4-b0bc-53f6-ba39-c1ca589b1712
-- title:
--   Weight Order Lemmas: dd mul mem
-- statement:
--   The Weight Order Lemmas construction uses the dd mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1592-L1596
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1592-L1596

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

theorem GlobalTheory.WeightOrderLemmas.dd_mul_mem {ν μ : Fin n → ℕ} {e : ℕ} (hμ : ∀ k, ν k + e = μ k) {f : MvPolynomial (Fin n × Fin n) K}
    (hf : f ∈ dualWeyl K n n ν) : dd K n ^ e * f ∈ dualWeyl K n n μ := by sorry
