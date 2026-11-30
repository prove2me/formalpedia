-- Prove2me | Theorems.hex_6c.hex_33.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_complete
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.complete
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:27.26767+00:00
-- url     : https://prove2.me/theorems/6c33d2d0-ec0e-55d9-86f8-68801971e5b3
-- title:
--   TZ: complete
-- statement:
--   The TZ construction uses the complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L85-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L85-L120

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.complete {n : ℕ} (v : Fin n → ℤ) (hv : v ≠ 0) (i0 : Fin n) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (m : ℤ), U * V = 1 ∧ V * U = 1 ∧ m ≠ 0 ∧
      v = m • fun i => U i i0 := by sorry
