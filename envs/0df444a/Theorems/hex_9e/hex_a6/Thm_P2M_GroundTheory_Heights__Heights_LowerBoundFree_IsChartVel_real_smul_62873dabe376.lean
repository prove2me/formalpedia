-- Prove2me | Theorems.hex_9e.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_IsChartVel_real_smul_62873dabe376
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_IsChartVel_real_smul_62873dabe376
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:06:11.760068+00:00
-- url     : https://prove2.me/theorems/9ea6489b-aefb-5bd3-ada8-6adc23582350
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Is Chart Vel real smul 62873dabe376: P2 M Ground Theory Heights  Heights Lower Bound Free Is Chart Vel real smul 62873dabe376
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Is Chart Vel real smul 62873dabe376 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Is Chart Vel real smul 62873dabe376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartMargin.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartMargin.lean#L21-L42

import Mathlib
import Definitions.hex_37.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLevi
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
import Definitions.hex_e0.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartMargin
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_IsChartVel_real_smul_62873dabe376 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)}
    {d : ℕ} {M : CxModel P d} {e : OpenPartialHomeomorph M.Xc (Fin d → ℂ)} {z w : (Σ k, ι k) → ℂ}
    {v : Fin d → ℂ} (h : IsChartVel M e z w v) (r : ℝ) : IsChartVel M e z (r • w) (r • v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«IsChartVel».«real_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_IsChartVel_real_smul_62873dabe376
