-- Prove2me | Theorems.hex_bd.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcExample_dualIdeal_eq_bot_208835b84bed
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcExample_dualIdeal_eq_bot_208835b84bed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:26.397118+00:00
-- url     : https://prove2.me/theorems/bdb79296-2104-5b0e-85c3-cc9ee76cc0c9
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Example dual Ideal eq bot 208835b84bed: P2 M Ground Theory Heights  Heights Dual Stacked Exc Example dual Ideal eq bot 208835b84bed
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Example dual Ideal eq bot 208835b84bed construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Example dual Ideal eq bot 208835b84bed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExc.lean#L62-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExc.lean#L62-L110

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

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcExample_dualIdeal_eq_bot_208835b84bed {F : HermLattice ℚ 1} {T : Type} [Fintype T] [Subsingleton T] (t₀ : T)
    (b : Module.Basis T ℤ (dualLattice F)) : dualIdeal b = ⊥ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcExample».«dualIdeal_eq_bot» := P2M_GroundTheory_Heights__Heights_DualStackedExcExample_dualIdeal_eq_bot_208835b84bed
