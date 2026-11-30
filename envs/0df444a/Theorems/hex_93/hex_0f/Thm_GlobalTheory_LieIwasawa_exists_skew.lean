-- Prove2me | Theorems.hex_93.hex_0f.Thm_GlobalTheory_LieIwasawa_exists_skew
-- name    : GlobalTheory.LieIwasawa.exists_skew
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:53.869298+00:00
-- url     : https://prove2.me/theorems/930f2daa-1908-400e-a417-55d58fe78ed1
-- title:
--   Lie Iwasawa: exists skew
-- statement:
--   The Lie Iwasawa construction uses the exists skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L25-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L25-L65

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

theorem GlobalTheory.LieIwasawa.exists_skew (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (s : ℂ) (hs : star s = s)
    (u x : Fin n → ℂ) (hu : D *ᵥ u = s • u) (hx : D *ᵥ x = s • x) (hr : star x ⬝ᵥ x ≠ 0)
    (him : star x ⬝ᵥ u + star u ⬝ᵥ x = 0) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Zᴴ = -Z ∧ D * Z = Z * D ∧ Z *ᵥ x = u ∧
      ∀ y, star x ⬝ᵥ y = 0 → star u ⬝ᵥ y = 0 → Z *ᵥ y = 0 := by sorry
