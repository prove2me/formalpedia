-- Prove2me | Theorems.hex_4d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_levi_of_contDiffOn_309f90ebce93
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_levi_of_contDiffOn_309f90ebce93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:48.435144+00:00
-- url     : https://prove2.me/theorems/4d09dc2d-0ea9-50d1-bbe3-ff66dfe26a4b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free continuous On levi of cont Diff On 309f90ebce93: P2 M Ground Theory Heights  Heights Lower Bound Free continuous On levi of cont Diff On 309f90ebce
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free continuous On levi of cont Diff On 309f90ebce93 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free continuous On levi of cont Diff On 309f90ebce93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartLevi.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartLevi.lean#L14-L25

import Mathlib
import Definitions.hex_7e.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
import Definitions.hex_17.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_levi_of_contDiffOn_309f90ebce93 {n : ℕ} {f : (Fin n → ℂ) → ℝ} {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 2 f W) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → ℂ) => levi f p.1 p.2) (W ×ˢ Set.univ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«continuousOn_levi_of_contDiffOn» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_levi_of_contDiffOn_309f90ebce93
