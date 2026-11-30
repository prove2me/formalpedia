-- Prove2me | Theorems.hex_c1.hex_df.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:58.790115+00:00
-- url     : https://prove2.me/theorems/c1df31cb-c9f6-5c02-8602-6d556816d15c
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mult At eq of mul mem fe78fe3677c7: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mult At eq of mul mem fe78fe3677c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mult At eq of mul mem fe78fe3677c7 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mult At eq of mul mem fe78fe3677c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L56-L62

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

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7 {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]
    {I J W : Ideal (MRing ι)} (hIJ : I ≤ J) {s : MRing ι} (hs : s ∉ W) (hsJ : ∀ x ∈ J, s * x ∈ I) :
    multAt I W = multAt J W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«multAt_eq_of_mul_mem» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7
