-- Prove2me | Theorems.hex_c3.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_contDiff_intervalIntegral_param
-- name    : GroundTheory.Automorphic.ArchWhittaker.contDiff_intervalIntegral_param
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:44:11.918995+00:00
-- url     : https://prove2.me/theorems/c3d5c84e-e186-5ea2-8790-2a57d7ca5adf
-- title:
--   Arch Whittaker: cont Diff interval Integral param
-- statement:
--   The Arch Whittaker construction uses the cont Diff interval Integral param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L178-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L178-L208

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.contDiff_intervalIntegral_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {Φ : P × ℝ → E'} (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun Y => ∫ θ in a..b, Φ (Y, θ)) := by sorry
