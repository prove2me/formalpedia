-- Prove2me | Theorems.hex_83.hex_ff.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TraceLipschitz_st_lip
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.st_lip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:12.594153+00:00
-- url     : https://prove2.me/theorems/83ff4600-0002-4197-916d-bcb72c7dc8ed
-- title:
--   Trace Lipschitz: st lip
-- statement:
--   The Trace Lipschitz construction uses the st lip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L42-L67

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.st_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ,
    |Real.smoothTransition a - Real.smoothTransition b| ≤ K * |a - b| := by sorry
