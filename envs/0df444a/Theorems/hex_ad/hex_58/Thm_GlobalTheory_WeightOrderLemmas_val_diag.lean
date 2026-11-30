-- Prove2me | Theorems.hex_ad.hex_58.Thm_GlobalTheory_WeightOrderLemmas_val_diag
-- name    : GlobalTheory.WeightOrderLemmas.val_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:29:23.672066+00:00
-- url     : https://prove2.me/theorems/ad589a87-2238-4bd6-8ce3-83f21fb4ac2d
-- title:
--   Weight Order Lemmas: val diag
-- statement:
--   The Weight Order Lemmas construction uses the val diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L843-L867
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L843-L867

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

theorem GlobalTheory.WeightOrderLemmas.val_diag {A : Type} [CommRing A] [Algebra K A] (g : Ix → Matrix (Fin n) (Fin n) A) (t : Ix)
    (d : Fin n → A) {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K} (hP : Deg Prod.fst a P) :
    aeval (val h fun s => g s * if s = t then Matrix.diagonal d else 1) P =
      (∏ k, d k ^ mu h a t k) * aeval (val h g) P := by sorry
