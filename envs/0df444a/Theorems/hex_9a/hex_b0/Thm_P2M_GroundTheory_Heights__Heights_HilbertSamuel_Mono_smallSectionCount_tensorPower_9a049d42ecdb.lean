-- Prove2me | Theorems.hex_9a.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_tensorPower_9a049d42ecdb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_tensorPower_9a049d42ecdb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:12.849209+00:00
-- url     : https://prove2.me/theorems/9ab0488e-ac75-5c16-a821-6697dc0c293e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count tensor Power 9a049d42ecdb: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count tensor Power 9a049d42
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count tensor Power 9a049d42ecdb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count tensor Power 9a049d42ecdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L174-L178

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_tensorPower_9a049d42ecdb (y : (Σ k, ι k) → Ω) (M : HermLine ι) (a m : ℕ) :
    smallSectionCount (IsSmallH (mCoordIdeal y) y (Inter.hermZpow M a)) (chartLat y (Inter.hermZpow M a).a) m =
      smallSectionCount (IsSmallH (mCoordIdeal y) y M) (chartLat y M.a) (a * m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«smallSectionCount_tensorPower» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_tensorPower_9a049d42ecdb
