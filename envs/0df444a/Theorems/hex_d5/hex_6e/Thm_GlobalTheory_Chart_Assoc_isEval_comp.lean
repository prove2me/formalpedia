-- Prove2me | Theorems.hex_d5.hex_6e.Thm_GlobalTheory_Chart_Assoc_isEval_comp
-- name    : GlobalTheory.Chart.Assoc.isEval_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:23:48.399754+00:00
-- url     : https://prove2.me/theorems/d56ed01c-ec3e-563e-aa19-d4a88d08faa1
-- title:
--   Assoc: is Eval comp
-- statement:
--   The Assoc construction uses the is Eval comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AssocEval.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AssocEval.lean#L13-L20

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_be.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AssocEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Chart GlobalTheory.Chart.Assoc

theorem GlobalTheory.Chart.Assoc.isEval_comp (p : ℕ) {O A B σ : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A]
    [Algebra O B] {x : σ → A} {E : MvPowerSeries σ O →ₐ[O] A} (φ : A →ₐ[O] B) (h : IsEval p x E) :
    IsEval p (fun i => φ (x i)) (φ.comp E) := by sorry
