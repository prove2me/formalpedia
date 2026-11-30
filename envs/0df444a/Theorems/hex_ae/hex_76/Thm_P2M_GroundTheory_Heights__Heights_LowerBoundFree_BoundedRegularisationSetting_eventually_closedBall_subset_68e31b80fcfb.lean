-- Prove2me | Theorems.hex_ae.hex_76.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_closedBall_subset_68e31b80fcfb
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_closedBall_subset_68e31b80fcfb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:47.89365+00:00
-- url     : https://prove2.me/theorems/ae76518d-9656-513c-b3b0-2eed149f8f1e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Setting eventually closed Ball subset 68e31b80fcfb: P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisat
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Setting eventually closed Ball subset 68e31b80fcfb construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Setting eventually closed Ball subset 68e31b80fcfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/BRegWeightLevi.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/BRegWeightLevi.lean#L17-L30

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_81.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_BRegWeightLevi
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
open Filter Topology Metric ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)} {a : K → ℤ}
  {w : ((Σ k, ι k) → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_closedBall_subset_68e31b80fcfb (S : BoundedRegularisationSetting M Xo a w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ closure (S.B.mid j),
      closedBall (S.B.chart j x) t ⊆ (S.B.chart j).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BoundedRegularisationSetting».«eventually_closedBall_subset» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_closedBall_subset_68e31b80fcfb
