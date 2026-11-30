-- Prove2me | Theorems.hex_5d.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:18:22.321823+00:00
-- url     : https://prove2.me/theorems/5dcc675e-cd5e-40fd-9fc9-3f11433f23db
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count le of inj On 6ef51f01e017: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count le of inj On 6ef51f01
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count le of inj On 6ef51f01e017 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono small Section Count le of inj On 6ef51f01e017 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L124-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L124-L138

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017 {P Q : ℕ → Ω → Prop} {La La' : ℕ → AddSubgroup Ω} {n : ℕ} (φ : Ω → Ω)
    (hinj : Set.InjOn φ (La n)) (hmaps : ∀ s ∈ La n, P n s → φ s ∈ La' n ∧ Q n (φ s))
    (hfin : {s : La' n | Q n (s : Ω)}.Finite) : smallSectionCount P La n ≤ smallSectionCount Q La' n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«smallSectionCount_le_of_injOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017
