-- Prove2me | Theorems.hex_d9.hex_40.Thm_GlobalTheory_WeightOrderLemmas_exists_harm_inv
-- name    : GlobalTheory.WeightOrderLemmas.exists_harm_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:01.803731+00:00
-- url     : https://prove2.me/theorems/d9404c36-39e9-513a-a517-c66a50f22cdc
-- title:
--   Weight Order Lemmas: exists harm inv
-- statement:
--   The Weight Order Lemmas construction uses the exists harm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1062-L1084
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1062-L1084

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.exists_harm_inv (φ : K →+* ℂ) {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K}
    (hP : Deg Prod.fst a P) (hI : Inv P) :
    ∃ Q : MvPolynomial (Lt Ix p q n) K, Deg Prod.fst a Q ∧ Inv Q ∧ (∀ i, lp xl yl i Q = 0) ∧ aeval (val h (gen K n)) Q = aeval (val h (gen K n)) P := by sorry
