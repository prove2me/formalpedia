-- Prove2me | Theorems.hex_54.hex_e9.Thm_GlobalTheory_LieIwasawa_star_dot_mulVec
-- name    : GlobalTheory.LieIwasawa.star_dot_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:44:17.320803+00:00
-- url     : https://prove2.me/theorems/54e90a55-6074-41b4-ab83-d6787a451306
-- title:
--   Lie Iwasawa: star dot mul Vec
-- statement:
--   The Lie Iwasawa construction uses the star dot mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L11-L13

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LieIwasawa
variable {n : ℕ}

theorem GlobalTheory.LieIwasawa.star_dot_mulVec (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (a b : Fin n → ℂ) :
    star a ⬝ᵥ D *ᵥ b = star (D *ᵥ a) ⬝ᵥ b := by sorry
