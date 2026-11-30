-- Prove2me | Theorems.hex_6b.hex_14.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcExample_graphIdeal_bot_e872d7c0870c
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcExample_graphIdeal_bot_e872d7c0870c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:24.772278+00:00
-- url     : https://prove2.me/theorems/6b14d434-9c0c-5bd6-aa62-046180ad486c
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Example graph Ideal bot e872d7c0870c: P2 M Ground Theory Heights  Heights Dual Stacked Exc Example graph Ideal bot e872d7c0870c
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Example graph Ideal bot e872d7c0870c construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Example graph Ideal bot e872d7c0870c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExc.lean#L112-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExc.lean#L112-L155

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcExample
open DualTopSimpleSubExample

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcExample_graphIdeal_bot_e872d7c0870c {T : Type} [Fintype T] [DecidableEq T] [Subsingleton T] (t₀ : T) (a : T → ℤ)
    (ha : a t₀ ≠ 0) :
    graphIdeal (⊥ : Ideal (MRing (dualBlocks T))) (linForm (stackedDiag a)) = ⊥ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcExample».«graphIdeal_bot» := P2M_GroundTheory_Heights__Heights_DualStackedExcExample_graphIdeal_bot_e872d7c0870c
