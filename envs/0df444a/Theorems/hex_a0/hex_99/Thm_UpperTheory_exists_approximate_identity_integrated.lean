-- Prove2me | Theorems.hex_a0.hex_99.Thm_UpperTheory_exists_approximate_identity_integrated
-- name    : UpperTheory.exists_approximate_identity_integrated
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:18.141883+00:00
-- url     : https://prove2.me/theorems/a099e818-51fc-577a-980d-668846c55f09
-- title:
--   Upper Theory: exists approximate identity integrated
-- statement:
--   The Upper Theory construction uses the exists approximate identity integrated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsApproximateIdentityIntegrated.lean#L6-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsApproximateIdentityIntegrated.lean#L6-L61

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsApproximateIdentityIntegrated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.exists_approximate_identity_integrated :
    ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (N : Set G), N ∈ 𝓝 (1 : G) → ∃ f : CompactlySupportedContinuousMap G ℂ, ∀ (v : H) (r : ℝ), (∀ g ∈ N, ‖π g v - v‖ ≤ r) → ‖π.integrated μ (UnitaryRep.ccToL1 μ f) v - v‖ ≤ r := by sorry
