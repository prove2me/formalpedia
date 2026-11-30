-- Prove2me | Theorems.hex_7c.hex_ea.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_cz_mulVec
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.cz_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:43.952029+00:00
-- url     : https://prove2.me/theorems/7cea7a33-edcd-4002-acfa-e8354fdcfdc0
-- title:
--   TZ: cz mul Vec
-- statement:
--   The TZ construction uses the cz mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L27-L29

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.cz_mulVec (U : Matrix ι ι ℤ) (c : ι → ℤ) : cz (U *ᵥ c) = mz U *ᵥ cz c := by sorry
