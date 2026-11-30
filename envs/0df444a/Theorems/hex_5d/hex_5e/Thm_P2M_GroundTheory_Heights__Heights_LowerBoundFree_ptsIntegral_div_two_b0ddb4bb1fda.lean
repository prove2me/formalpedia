-- Prove2me | Theorems.hex_5d.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ptsIntegral_div_two_b0ddb4bb1fda
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ptsIntegral_div_two_b0ddb4bb1fda
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:32.523944+00:00
-- url     : https://prove2.me/theorems/5d5e780a-3b2e-5761-82a8-5fb2da15381a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free pts Integral div two b0ddb4bb1fda: P2 M Ground Theory Heights  Heights Lower Bound Free pts Integral div two b0ddb4bb1fda
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free pts Integral div two b0ddb4bb1fda construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free pts Integral div two b0ddb4bb1fda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuMeasureLimit.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuMeasureLimit.lean#L14-L42

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_06.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegMass
import Definitions.hex_8b.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTruncLimit
import Definitions.hex_6c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTail
import Definitions.hex_07.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomTail
import Definitions.hex_fd.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomMeanMass
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ptsIntegral_div_two_b0ddb4bb1fda {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}
    (P : Ideal (MRing ι)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ) :
    ptsIntegral (e := e) P φ (fun z => g z / 2) = ptsIntegral (e := e) P φ g / 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ptsIntegral_div_two» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ptsIntegral_div_two_b0ddb4bb1fda
