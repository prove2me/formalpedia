-- Prove2me | Theorems.hex_d8.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_coeff_tendsto_b18809509765
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_coeff_tendsto_b18809509765
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:39.126932+00:00
-- url     : https://prove2.me/theorems/d85fb18f-daf2-5bb4-8de9-80f198ab8c90
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps coeff tendsto b18809509765: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps coeff tendsto b18809509765
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps coeff tendsto b18809509765 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Eps coeff tendsto b18809509765 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitEps.lean#L16-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitEps.lean#L16-L52

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
import Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_72.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesLimitEps
open Matrix

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_coeff_tendsto_b18809509765 {N : ℕ} (c : ℕ → ℝ → ℝ) (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ q : ℕ, 1 ≤ q → ∀ᶠ t in 𝓝[>] (0 : ℝ), f q t = ∑ i ∈ Finset.range N, c i t * (1 / (q : ℝ)) ^ i)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (f q) (𝓝[>] 0) (𝓝 (g q))) :
    ∃ ℓ : ℕ → ℝ, (∀ i < N, Tendsto (c i) (𝓝[>] 0) (𝓝 (ℓ i))) ∧
      ∀ q : ℕ, 1 ≤ q → g q = ∑ i ∈ Finset.range N, ℓ i * (1 / (q : ℝ)) ^ i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesLimitEps».«coeff_tendsto» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitEps_coeff_tendsto_b18809509765
