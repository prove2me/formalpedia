-- Prove2me | Theorems.hex_ac.hex_5c.Thm_GlobalTheory_QLog_hasVal_subst
-- name    : GlobalTheory.QLog.hasVal_subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:37:27.115473+00:00
-- url     : https://prove2.me/theorems/ac5c0b33-35dc-54b6-850f-00b1e8770a1a
-- title:
--   QLog: has Val subst
-- statement:
--   The QLog construction uses the has Val subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEvaluationSubstCompatibleThickening.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEvaluationSubstCompatibleThickening.lean#L14-L33

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_69.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailSubstPAdicallySmallOfIntegralDifferentialStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValSubstPolyStatement
import Definitions.hex_71.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEvaluationSubstCompatibleThickening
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog

theorem GlobalTheory.QLog.hasVal_subst : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ E : MvPowerSeries σ B →ₐ[B] B, IsEval p z E → ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (u : τ → MvPowerSeries σ B) (f : MvPowerSeries τ Q) (q : Q), (∀ j, constantCoeff (u j) = 0) → DIn (⊤ : Ideal B) f → HasVal p (fun j => E (u j)) f q → HasVal p z (subst (up Q u) f) q := by sorry
