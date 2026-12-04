-- Prove2me | Theorems.hex_7b.hex_8e.Thm_GlobalTheory_Orb_contDiff_integral_param
-- name    : GlobalTheory.Orb.contDiff_integral_param
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:13:50.46747+00:00
-- url     : https://prove2.me/theorems/7b8e423e-48ab-5e18-88e0-1c4901ce85df
-- title:
--   Orb: cont Diff integral param
-- statement:
--   The Orb construction uses the cont Diff integral param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L14-L49

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb

theorem GlobalTheory.Orb.contDiff_integral_param {H X P : Type} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [T2Space H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P] {k : H → X} (hk : Continuous k) {φ : H → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {Ψ : P × X → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ fun p => ∫ x, φ x * Ψ (p, k x) ∂μ := by sorry
