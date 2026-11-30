-- Prove2me | Theorems.hex_d3.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_orbitRep_orbitRep_61aee1618f91
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_orbitRep_orbitRep_61aee1618f91
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:18.809147+00:00
-- url     : https://prove2.me/theorems/d39ab05e-42c8-5cba-a6eb-231b11e69db6
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly orbit Rep orbit Rep 61aee1618f91: P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly orbit Rep orbit Rep 61aee1618f91
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly orbit Rep orbit Rep 61aee1618f91 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly orbit Rep orbit Rep 61aee1618f91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L22-L23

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_orbitRep_orbitRep_61aee1618f91 (z : (Σ k, ι k) → ℂ) : orbitRep (orbitRep z) = orbitRep z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TopNPoly».«orbitRep_orbitRep» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_orbitRep_orbitRep_61aee1618f91
