-- Prove2me | Theorems.hex_9e.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_inner_eventuallyEq_6cbd8e1f2ef6
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_inner_eventuallyEq_6cbd8e1f2ef6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:43.340955+00:00
-- url     : https://prove2.me/theorems/9eeea94f-b176-5892-8af4-8619fdfe6338
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve inner eventually Eq 6cbd8e1f2ef6: P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve inner eventually Eq 6cbd8e1f2ef6
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve inner eventually Eq 6cbd8e1f2ef6 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve inner eventually Eq 6cbd8e1f2ef6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L39-L44

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_inner_eventuallyEq_6cbd8e1f2ef6 (z : Fin 1 → ℂ) (hz : normSqSum z < 1) :
    (fun w => wirtingerBar
        (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ)) 0 w)
      =ᶠ[𝓝 z] fun w => (2⁻¹ * (1 - normSqSum w)⁻¹ : ℝ) • w 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«BarCurve».«inner_eventuallyEq» := P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_inner_eventuallyEq_6cbd8e1f2ef6
