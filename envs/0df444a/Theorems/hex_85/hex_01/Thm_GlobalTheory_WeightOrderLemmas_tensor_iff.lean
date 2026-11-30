-- Prove2me | Theorems.hex_85.hex_01.Thm_GlobalTheory_WeightOrderLemmas_tensor_iff
-- name    : GlobalTheory.WeightOrderLemmas.tensor_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:25.135574+00:00
-- url     : https://prove2.me/theorems/85018ee5-7323-5322-9a74-71e95d358dc2
-- title:
--   Weight Order Lemmas: tensor iff
-- statement:
--   The Weight Order Lemmas construction uses the tensor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1640-L1668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1640-L1668

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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

theorem GlobalTheory.WeightOrderLemmas.tensor_iff [CharZero K] {ν μ : Ix → Fin n → ℕ} {e : Ix → ℕ} (hν : ∀ t, Antitone (ν t))
    (hμ : ∀ t k, ν t k + e t = μ t k) (G : MvPolynomial (Ix × Fin n × Fin n) K) :
    G ∈ tensorLat K K (fun t => dualWeyl K n n (μ t)) ↔
      ∃ F ∈ tensorLat K K (fun t => dualWeyl K n n (ν t)), G = (∏ t, (gen K n t).det ^ e t) * F := by sorry
