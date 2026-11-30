-- Prove2me | Theorems.hex_a9.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_logNormHolo_of_continuousOn_22c48ed5e62b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_logNormHolo_of_continuousOn_22c48ed5e62b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:24.900132+00:00
-- url     : https://prove2.me/theorems/a9c67bd9-b38d-413e-a3e0-19f4d9e079ba
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit log Norm Holo of continuous On 22c48ed5e62b: P2 M Ground Theory Heights  Heights Analytic Limit log Norm Holo of continuous On 22c48ed5e62b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit log Norm Holo of continuous On 22c48ed5e62b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit log Norm Holo of continuous On 22c48ed5e62b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormHolo.lean#L25-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormHolo.lean#L25-L50

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_logNormHolo_of_continuousOn_22c48ed5e62b {X : Type} [TopologicalSpace X] {D : ℕ} (A : FinHolAtlas D X)
    {W : Set X} {g : X → ℂ} (hW : IsOpen W) (hg : A.HoloOn W g) (hgc : ContinuousOn g W)
    (hne : ∀ y ∈ W, g y ≠ 0) {y : X} (hy : y ∈ W) : ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      V ⊆ W ∧ ∃ G : X → ℂ, A.HoloOn V G ∧ ∀ z ∈ V, Real.log ‖g z‖ = (G z).re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«logNormHolo_of_continuousOn» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_logNormHolo_of_continuousOn_22c48ed5e62b
