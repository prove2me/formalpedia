-- Prove2me | Theorems.hex_65.hex_4d.Thm_GlobalTheory_WeightOrderLemmas_cof_surj
-- name    : GlobalTheory.WeightOrderLemmas.cof_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:27.528134+00:00
-- url     : https://prove2.me/theorems/654d13f9-4ea6-5265-a449-f2e5889fcf67
-- title:
--   Weight Order Lemmas: cof surj
-- statement:
--   The Weight Order Lemmas construction uses the cof surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1545-L1580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1545-L1580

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

theorem GlobalTheory.WeightOrderLemmas.cof_surj (φ : K →+* ℂ) (a : Row Ix p q → ℕ) (ha : ∀ t, Antitone fun i => a (t, Sum.inl i))
    (hb : ∀ t, Antitone fun i => a (t, Sum.inr i)) (hμ : ∀ t, Antitone (mu h a t))
    {F : MvPolynomial (Ix × Fin n × Fin n) K} (hF : F ∈ tensorLat K K fun t => dualWeyl K n n (mu h a t)) :
    ∃ Q : MvPolynomial (Lt Ix p q n) K, Deg Prod.fst a Q ∧ Inv Q ∧ (∀ i, lp xl yl i Q = 0) ∧
      aeval (val h (gen K n)) Q = F := by sorry
