-- Prove2me | Theorems.hex_d3.hex_ea.Thm_GlobalTheory_CompanionTheory_ShimStep_integral_holo
-- name    : GlobalTheory.CompanionTheory.ShimStep.integral_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:56.058287+00:00
-- url     : https://prove2.me/theorems/d3ea3e11-88cf-5915-b590-51dfa00ffaad
-- title:
--   Shim Step: integral holo
-- statement:
--   The Shim Step construction uses the integral holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L32-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L32-L74

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep

theorem GlobalTheory.CompanionTheory.ShimStep.integral_holo (hHI : HI) {X : Type} [MeasurableSpace X] (m : Measure X) (F : ℂ → X → ℂ)
    (hmeas : ∀ s ∈ HP (1 / 4), AEStronglyMeasurable (F s) m)
    (hdiff : ∀ x, DifferentiableOn ℂ (fun s => F s x) (HP (1 / 4)))
    (hbound : ∀ b : ℝ, ∃ (C : ℝ) (g : X → ℝ), 0 ≤ C ∧ Integrable g m ∧ (∀ x, 0 ≤ g x) ∧
      ∀ s x, 1 / 4 < s.re → s.re ≤ b → ‖F s x‖ ≤ C * Real.exp (C * s.im ^ 2) * g x) :
    DifferentiableOn ℂ (fun s => ∫ x, F s x ∂m) (HP (1 / 4)) ∧
    ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 4 < s.re → s.re ≤ b →
      ‖∫ x, F s x ∂m‖ ≤ C * Real.exp (C * s.im ^ 2) := by sorry
