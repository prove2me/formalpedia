-- Prove2me | Theorems.hex_96.hex_78.Thm_GlobalTheory_WeightOrderLemmas_shift_rename_ne
-- name    : GlobalTheory.WeightOrderLemmas.shift_rename_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:51.21225+00:00
-- url     : https://prove2.me/theorems/9678beee-dc3e-52ed-afa3-025058b1a75d
-- title:
--   Weight Order Lemmas: shift rename ne
-- statement:
--   The Weight Order Lemmas construction uses the shift rename ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1451-L1459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1451-L1459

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

theorem GlobalTheory.WeightOrderLemmas.shift_rename_ne {m : ℕ} {ρ : Fin m → Row Ix p q} (e : Fin n → Fin n) {r : Row Ix p q} (hr : ∀ i, ρ i ≠ r)
    (r' : Row Ix p q) (c : K) (H : MvPolynomial (Fin n × Fin m) K) :
    shift r r' c (rename (fun v => ((ρ v.2, e v.1) : Lt Ix p q n)) H) =
      rename (fun v => ((ρ v.2, e v.1) : Lt Ix p q n)) H := by sorry
