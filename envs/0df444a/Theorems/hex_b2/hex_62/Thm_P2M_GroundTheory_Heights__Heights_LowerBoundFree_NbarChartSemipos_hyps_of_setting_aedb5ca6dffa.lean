-- Prove2me | Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:32.145716+00:00
-- url     : https://prove2.me/theorems/b262786f-c7dc-5e1d-bc95-8438606a25ee
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Chart Semipos hyps of setting aedb5ca6dffa: P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Chart Semipos hyps of setting aedb5ca6df
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Chart Semipos hyps of setting aedb5ca6dffa construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Chart Semipos hyps of setting aedb5ca6dffa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StNbarChartSemipos.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StNbarChartSemipos.lean#L33-L43

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
import Definitions.hex_39.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
import Definitions.hex_d0.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarChartSemipos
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa (X : ComponentSetting D O Lt) {c : ℝ} (hc : 0 < c) :
    ∃ t δ : ℝ, 0 < t ∧ X.M.atlas.Smooth (X.S.regWeight t) ∧
      (∀ k : Fin X.S.R.N, ∀ x ∈ X.S.R.mid k, ∀ w : Fin D.n → ℂ,
        -δ * ‖w‖ ^ 2 ≤ levi (X.S.R.chartFun (X.S.regWeight t) k) (X.S.R.chart k x) w) ∧
      ((1 : ℕ) : ℝ) * δ ≤ ((1 : ℕ) : ℝ) * c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«NbarChartSemipos».«hyps_of_setting» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa
