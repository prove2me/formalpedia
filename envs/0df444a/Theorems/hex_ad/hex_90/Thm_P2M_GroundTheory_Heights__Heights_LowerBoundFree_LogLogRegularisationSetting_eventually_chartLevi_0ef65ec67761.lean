-- Prove2me | Theorems.hex_ad.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_eventually_chartLevi_0ef65ec67761
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_eventually_chartLevi_0ef65ec67761
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:49.602127+00:00
-- url     : https://prove2.me/theorems/ad902c13-8203-57b0-aab2-57d68486cec8
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting eventually chart Levi 0ef65ec67761: P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Sett
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting eventually chart Levi 0ef65ec67761 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting eventually chart Levi 0ef65ec67761 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLevi.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLevi.lean#L31-L39

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_39.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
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
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)} {A : HermLine ι}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_eventually_chartLevi_0ef65ec67761 (S : LogLogRegularisationSetting M Xo A) (hS : S.IsTied) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.atlas.Smooth (S.regWeight t) ∧
      ∀ k : Fin S.R.N, ∀ x ∈ S.R.mid k, ∀ w : Fin d → ℂ,
        -(4 * S.Cη * S.e1 t) * ‖w‖ ^ 2 ≤
          levi (S.R.chartFun (S.regWeight t) k) (S.R.chart k x) w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LogLogRegularisationSetting».«eventually_chartLevi» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_eventually_chartLevi_0ef65ec67761
