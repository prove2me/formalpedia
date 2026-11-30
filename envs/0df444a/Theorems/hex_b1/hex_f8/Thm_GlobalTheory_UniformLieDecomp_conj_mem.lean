-- Prove2me | Theorems.hex_b1.hex_f8.Thm_GlobalTheory_UniformLieDecomp_conj_mem
-- name    : GlobalTheory.UniformLieDecomp.conj_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:49:17.948129+00:00
-- url     : https://prove2.me/theorems/b1f8ac93-99d2-5df2-a93b-2661131c690e
-- title:
--   Uniform Lie Decomp: conj mem
-- statement:
--   The Uniform Lie Decomp construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactIsometryLieAlgebraBound.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactIsometryLieAlgebraBound.lean#L58-L66

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformBoundedRightInverse
import Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UniformLieDecomp
variable {n : ℕ}

theorem GlobalTheory.UniformLieDecomp.conj_mem (A B R X : Matrix (Fin n) (Fin n) ℂ) (hR : IsUnit R.det) (hB : Rᴴ * A * R = B)
    (hX : Xᴴ * A + A * X = 0) : (R⁻¹ * X * R)ᴴ * B + B * (R⁻¹ * X * R) = 0 := by sorry
