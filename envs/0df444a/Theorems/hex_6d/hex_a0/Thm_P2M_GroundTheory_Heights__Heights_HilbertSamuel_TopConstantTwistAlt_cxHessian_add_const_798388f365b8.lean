-- Prove2me | Theorems.hex_6d.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_cxHessian_add_const_798388f365b8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_cxHessian_add_const_798388f365b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:15.437833+00:00
-- url     : https://prove2.me/theorems/6da0dac0-24dc-487f-a946-bad1b4cf1e89
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt cx Hessian add const 798388f365b8: P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt cx Hessian add co
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt cx Hessian add const 798388f365b8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Top Constant Twist Alt cx Hessian add const 798388f365b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopConstantTwist.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopConstantTwist.lean#L19-L23

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_73.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PTelescope
import Definitions.hex_f5.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheetA
import Definitions.hex_75.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopConstantTwist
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TopConstantTwistAlt
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_cxHessian_add_const_798388f365b8 (f : (Fin e → ℂ) → ℝ) (C : ℝ) (y : Fin e → ℂ) :
    cxHessian (fun y' => f y' + C) y = cxHessian f y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TopConstantTwistAlt».«cxHessian_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwistAlt_cxHessian_add_const_798388f365b8
