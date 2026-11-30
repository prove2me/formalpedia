-- Prove2me | Theorems.hex_98.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_second_bfd31cce2a4a
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_second_bfd31cce2a4a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:59.497948+00:00
-- url     : https://prove2.me/theorems/987df07e-abc8-5ab4-9e2d-241a3880e672
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup second bfd31cce2a4a: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup second bfd31cce2a4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup second bfd31cce2a4a construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mul mem sup second bfd31cce2a4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L88-L97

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
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_second_bfd31cce2a4a (P : Ideal (MRing (dualBlocks T))) (a : T → ℤ) (l t : T) :
    graphSecond l * (C (a t) * graphFirst t) ∈
      graphIdeal P (linForm (stackedDiag a)) ⊔ Ideal.span {graphSecond t} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«mul_mem_sup_second» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_second_bfd31cce2a4a
