-- Prove2me | Theorems.hex_87.hex_06.Thm_GlobalTheory_LieIwasawa_decomp
-- name    : GlobalTheory.LieIwasawa.decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:09.00526+00:00
-- url     : https://prove2.me/theorems/8706e5f8-8442-4b42-9792-af899e567ea6
-- title:
--   Lie Iwasawa: decomp
-- statement:
--   The Lie Iwasawa construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L141-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L141-L155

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

theorem GlobalTheory.LieIwasawa.decomp : ∀ (n : ℕ) (ε : Fin n → Bool) (D : Matrix (Fin n) (Fin n) ℂ),
    D = Matrix.diagonal (fun i => if ε i then 1 else -1) →
    ∀ x : Fin n → ℂ, star x ⬝ᵥ D *ᵥ x = 0 → ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ * D + D * X = 0 →
      ∃ (Z : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), Zᴴ = -Z ∧ Zᴴ * D + D * Z = 0 ∧
        (X - Z) *ᵥ x = c • x := by sorry
