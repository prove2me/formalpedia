-- Prove2me | Theorems.hex_c2.hex_d6.Thm_GlobalTheory_UniformLieDecomp_iso_vec
-- name    : GlobalTheory.UniformLieDecomp.iso_vec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:49:43.113241+00:00
-- url     : https://prove2.me/theorems/c2d62f1a-2fcd-4d8d-9d2e-66794d081590
-- title:
--   Uniform Lie Decomp: iso vec
-- statement:
--   The Uniform Lie Decomp construction uses the iso vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactIsometryLieAlgebraBound.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactIsometryLieAlgebraBound.lean#L75-L78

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

theorem GlobalTheory.UniformLieDecomp.iso_vec (A B R : Matrix (Fin n) (Fin n) ℂ) (hR : IsUnit R.det) (hB : Rᴴ * A * R = B)
    (v : Fin n → ℂ) (hv : star v ⬝ᵥ A *ᵥ v = 0) : star (R⁻¹ *ᵥ v) ⬝ᵥ B *ᵥ (R⁻¹ *ᵥ v) = 0 := by sorry
