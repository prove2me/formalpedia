-- Prove2me | Theorems.hex_82.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcExample_isStackedExc_reduction_84b926a588bc
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcExample_isStackedExc_reduction_84b926a588bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:16.752128+00:00
-- url     : https://prove2.me/theorems/82ce286a-e4d5-5d98-9cd2-48eb92ac35fa
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Example is Stacked Exc reduction 84b926a588bc: P2 M Ground Theory Heights  Heights Dual Stacked Exc Example is Stacked Exc reduction 84b926a588bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Example is Stacked Exc reduction 84b926a588bc construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Example is Stacked Exc reduction 84b926a588bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExc.lean#L157-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExc.lean#L157-L199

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

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcExample_isStackedExc_reduction_84b926a588bc {T : Type} [Fintype T] [DecidableEq T] [Subsingleton T] (t₀ : T)
    {F' : HermLattice ℚ 1} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (ha : a t₀ ≠ 0) (q : ℕ)
    [Fact q.Prime] (hdvd : (q : ℤ) ∣ a t₀) :
    IsStackedExc b' a (RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod q)) :
      MRing (stackedBlocks T) →+* MvPolynomial (Σ k, stackedBlocks T k) (ZMod q))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcExample».«isStackedExc_reduction» := P2M_GroundTheory_Heights__Heights_DualStackedExcExample_isStackedExc_reduction_84b926a588bc
