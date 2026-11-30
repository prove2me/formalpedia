-- Prove2me | Theorems.hex_bd.hex_89.Thm_GlobalTheory_LieIwasawa_star_sd
-- name    : GlobalTheory.LieIwasawa.star_sd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:03.457212+00:00
-- url     : https://prove2.me/theorems/bd896a1c-41d4-4d46-a384-6cf8153ae543
-- title:
--   Lie Iwasawa: star sd
-- statement:
--   The Lie Iwasawa construction uses the star sd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L8-L9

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

theorem GlobalTheory.LieIwasawa.star_sd (a b : Fin n → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by sorry
