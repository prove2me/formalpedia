-- Prove2me | Theorems.hex_59.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:17:26.685268+00:00
-- url     : https://prove2.me/theorems/593bacbc-1728-501a-8553-2cf9c5981082
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono const Shift h 602a22c4e417: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono const Shift h 602a22c4e417
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono const Shift h 602a22c4e417 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono const Shift h 602a22c4e417 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L272-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L272-L275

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417 (A : HermLine ι) (t : ℝ) (z : (Σ k, ι k) → ℂ) :
    (HermLine.constShift A t).h z = Real.exp (-t) * A.h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«constShift_h» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417
