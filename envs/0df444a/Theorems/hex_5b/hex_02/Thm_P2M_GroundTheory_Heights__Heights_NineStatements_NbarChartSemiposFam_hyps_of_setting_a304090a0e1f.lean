-- Prove2me | Theorems.hex_5b.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarChartSemiposFam_hyps_of_setting_a304090a0e1f
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_NbarChartSemiposFam_hyps_of_setting_a304090a0e1f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:08.309864+00:00
-- url     : https://prove2.me/theorems/5b0247da-28e3-5260-af9a-2b1afe9d9502
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Nbar Chart Semipos Fam hyps of setting a304090a0e1f: P2 M Ground Theory Heights  Heights Nine Statements Nbar Chart Semipos Fam hyps of setting a304
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Nbar Chart Semipos Fam hyps of setting a304090a0e1f construction uses the P2 M Ground Theory Heights  Heights Nine Statements Nbar Chart Semipos Fam hyps of setting a304090a0e1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StNbarChartSemiposFam.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StNbarChartSemiposFam.lean#L33-L43

import Mathlib
import Definitions.hex_17.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StStokesLimitFam
import Definitions.hex_d0.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarChartSemipos
import Definitions.hex_4e.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarChartSemiposFam
import Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_NbarChartSemiposFam_hyps_of_setting_a304090a0e1f (X : ComponentFamilySetting D) {c : ℝ} (hc : 0 < c) :
    ∃ t δ : ℝ, 0 < t ∧ X.M.atlas.Smooth (X.S.regWeight t) ∧
      (∀ k : Fin X.S.R.N, ∀ x ∈ X.S.R.mid k, ∀ w : Fin D.n → ℂ,
        -δ * ‖w‖ ^ 2 ≤ levi (X.S.R.chartFun (X.S.regWeight t) k) (X.S.R.chart k x) w) ∧
      ((1 : ℕ) : ℝ) * δ ≤ ((1 : ℕ) : ℝ) * c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«NbarChartSemiposFam».«hyps_of_setting» := P2M_GroundTheory_Heights__Heights_NineStatements_NbarChartSemiposFam_hyps_of_setting_a304090a0e1f
