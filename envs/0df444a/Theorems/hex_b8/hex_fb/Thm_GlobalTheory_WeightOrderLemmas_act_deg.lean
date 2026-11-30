-- Prove2me | Theorems.hex_b8.hex_fb.Thm_GlobalTheory_WeightOrderLemmas_act_deg
-- name    : GlobalTheory.WeightOrderLemmas.act_deg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:35.030826+00:00
-- url     : https://prove2.me/theorems/b8fb3a14-6246-5ecb-812e-a809f900f0bb
-- title:
--   Weight Order Lemmas: act deg
-- statement:
--   The Weight Order Lemmas construction uses the act deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L951-L962
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L951-L962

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.act_deg [CharZero K] (g : Ix → GL (Fin n) K) {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K}
    (hP : Deg Prod.fst a P) : Deg Prod.fst a (act g P) := by sorry
