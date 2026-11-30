-- Prove2me | Theorems.hex_b8.hex_bd.Thm_GlobalTheory_cutoff_deriv_bounds
-- name    : GlobalTheory.cutoff_deriv_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:00.845331+00:00
-- url     : https://prove2.me/theorems/b8bd4dcb-5f3d-4a0c-8704-a978256fcfcd
-- title:
--   Global Theory: cutoff deriv bounds
-- statement:
--   The Global Theory construction uses the cutoff deriv bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffDerivBound.lean#L6-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffDerivBound.lean#L6-L77

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_12.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff

theorem GlobalTheory.cutoff_deriv_bounds : ∀ χ : ℝ → ℝ, IsCutoff χ → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
    |deriv χ y| ≤ M ∧ |deriv (deriv χ) y| ≤ M ∧ deriv χ y ^ 2 ≤ M * χ y := by sorry
