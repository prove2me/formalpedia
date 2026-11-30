-- Prove2me | Theorems.hex_6f.hex_35.Thm_GlobalTheory_WeightOrderLemmas_map_val
-- name    : GlobalTheory.WeightOrderLemmas.map_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:55.357601+00:00
-- url     : https://prove2.me/theorems/6f35ac5d-664f-5cc5-98bf-9e1047393e6d
-- title:
--   Weight Order Lemmas: map val
-- statement:
--   The Weight Order Lemmas construction uses the map val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L705-L715
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L705-L715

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

theorem GlobalTheory.WeightOrderLemmas.map_val {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    (g : Ix → Matrix (Fin n) (Fin n) A) (P : MvPolynomial (Lt Ix p q n) K) :
    φ (aeval (val h g) P) = aeval (val h fun t => (g t).map φ) P := by sorry
