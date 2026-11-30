-- Prove2me | Theorems.hex_53.hex_54.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_prod_norm_zpow_add_422ea78f9976
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_prod_norm_zpow_add_422ea78f9976
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:21.301274+00:00
-- url     : https://prove2.me/theorems/53545d3b-fbfc-5865-a6d0-8b848fa33847
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly prod norm zpow add 422ea78f9976: P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly prod norm zpow add 422ea78f9976
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly prod norm zpow add 422ea78f9976 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly prod norm zpow add 422ea78f9976 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L49-L55

import Mathlib
import Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_3d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChangeOfModel
import Definitions.hex_75.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombExpand
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.TopNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_prod_norm_zpow_add_422ea78f9976 {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (a b : K → ℤ) (q : ℕ) :
    (∏ k, ‖c k‖ ^ ((q : ℤ) • a + ((1 : ℕ) : ℤ) • b) k) = (∏ k, ‖c k‖ ^ a k) ^ q * ∏ k, ‖c k‖ ^ b k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TopNPoly».«prod_norm_zpow_add» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_prod_norm_zpow_add_422ea78f9976
