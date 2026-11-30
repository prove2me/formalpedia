-- Prove2me | Theorems.hex_d9.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_prod_norm_zpow_comb_d1cc2b12bcb1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_prod_norm_zpow_comb_d1cc2b12bcb1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:39:35.513295+00:00
-- url     : https://prove2.me/theorems/d95e8b27-b9b4-5299-b46d-861c41b85223
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand prod norm zpow comb d1cc2b12bcb1: P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand prod norm zpow comb d1cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand prod norm zpow comb d1cc2b12bcb1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand prod norm zpow comb d1cc2b12bcb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNMixedExpand.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNMixedExpand.lean#L17-L24

import Mathlib
import Definitions.hex_d9.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNMixed
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_0f.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNMixedExpand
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.TopNMixedExpand
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_prod_norm_zpow_comb_d1cc2b12bcb1 {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (a b : K → ℤ) (q p : ℕ) :
    (∏ k, ‖c k‖ ^ ((q : ℤ) • a + (p : ℤ) • b) k) = (∏ k, ‖c k‖ ^ a k) ^ q * (∏ k, ‖c k‖ ^ b k) ^ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TopNMixedExpand».«prod_norm_zpow_comb» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_prod_norm_zpow_comb_d1cc2b12bcb1
