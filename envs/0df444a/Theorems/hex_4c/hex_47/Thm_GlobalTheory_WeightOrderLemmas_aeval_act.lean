-- Prove2me | Theorems.hex_4c.hex_47.Thm_GlobalTheory_WeightOrderLemmas_aeval_act
-- name    : GlobalTheory.WeightOrderLemmas.aeval_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:02.167004+00:00
-- url     : https://prove2.me/theorems/4c476146-fd45-56f3-8463-d3abd8c18a60
-- title:
--   Weight Order Lemmas: aeval act
-- statement:
--   The Weight Order Lemmas construction uses the aeval act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L913-L920
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L913-L920

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.WeightOrderLemmas.aeval_act {A : Type} [CommRing A] [Algebra K A] (v : Lt Ix p q n → A) (g : Ix → GL (Fin n) K)
    (P : MvPolynomial (Lt Ix p q n) K) :
    aeval v (act g P) = aeval (fun ℓ => ∑ j, algebraMap K A (mat g ℓ.1 ℓ.2 j) * v (ℓ.1, j)) P := by sorry
