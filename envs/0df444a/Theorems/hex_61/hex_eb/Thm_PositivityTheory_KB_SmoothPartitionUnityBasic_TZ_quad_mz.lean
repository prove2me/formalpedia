-- Prove2me | Theorems.hex_61.hex_eb.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_quad_mz
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.quad_mz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:46.812863+00:00
-- url     : https://prove2.me/theorems/61ebf261-afaa-41fd-b79a-a75abe7486fc
-- title:
--   TZ: quad mz
-- statement:
--   The TZ construction uses the quad mz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L35-L37

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.quad_mz (U : Matrix ι ι ℤ) (G : Matrix ι ι ℝ) (y : ι → ℝ) :
    (mz U *ᵥ y) ⬝ᵥ (G *ᵥ (mz U *ᵥ y)) = y ⬝ᵥ (((mz U)ᵀ * G * mz U) *ᵥ y) := by sorry
