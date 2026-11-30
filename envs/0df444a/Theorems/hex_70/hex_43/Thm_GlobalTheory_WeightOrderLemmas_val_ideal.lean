-- Prove2me | Theorems.hex_70.hex_43.Thm_GlobalTheory_WeightOrderLemmas_val_ideal
-- name    : GlobalTheory.WeightOrderLemmas.val_ideal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:23:43.852177+00:00
-- url     : https://prove2.me/theorems/7043e95e-70f7-5c02-b3cd-f2e1ab235183
-- title:
--   Weight Order Lemmas: val ideal
-- statement:
--   The Weight Order Lemmas construction uses the val ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L726-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L726-L734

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

theorem GlobalTheory.WeightOrderLemmas.val_ideal {A : Type} [CommRing A] [Algebra K A] (g : Ix → Matrix (Fin n) (Fin n) A)
    {P : MvPolynomial (Lt Ix p q n) K} (hP : P ∈ II Ix p q n K) : aeval (val h g) P = 0 := by sorry
