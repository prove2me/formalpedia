-- Prove2me | Theorems.hex_ab.hex_86.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_levi_real_smul_2673d476f42e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_levi_real_smul_2673d476f42e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:06:13.849179+00:00
-- url     : https://prove2.me/theorems/ab86b3fe-4587-5502-86df-d37ab54f6831
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free levi real smul 2673d476f42e: P2 M Ground Theory Heights  Heights Lower Bound Free levi real smul 2673d476f42e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free levi real smul 2673d476f42e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free levi real smul 2673d476f42e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartMargin.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartMargin.lean#L13-L19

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_levi_real_smul_2673d476f42e {κ : Type*} [Fintype κ] (φ : (κ → ℂ) → ℝ) (z w : κ → ℂ) (r : ℝ) :
    levi φ z (r • w) = r ^ 2 * levi φ z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«levi_real_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_levi_real_smul_2673d476f42e
