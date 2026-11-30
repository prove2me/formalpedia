-- Prove2me | Theorems.hex_d9.hex_80.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_sup_le_of_mul_mem_659c824513c1
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_sup_le_of_mul_mem_659c824513c1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:15.099313+00:00
-- url     : https://prove2.me/theorems/d980a857-3f14-5d5d-b25d-abf61876d8cb
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal sup le of mul mem 659c824513c1: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal sup le of mul mem 659c824513c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal sup le of mul mem 659c824513c1 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal sup le of mul mem 659c824513c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L64-L68

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_sup_le_of_mul_mem_659c824513c1 {A : Type*} [CommRing A] {I Q : Ideal A} (hQ : Q.IsPrime) {f g s : A} (hs : s ∉ Q)
    (hsg : s * g ∈ I ⊔ Ideal.span {f}) (hle : I ⊔ Ideal.span {f} ≤ Q) : I ⊔ Ideal.span {g} ≤ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«sup_le_of_mul_mem» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_sup_le_of_mul_mem_659c824513c1
