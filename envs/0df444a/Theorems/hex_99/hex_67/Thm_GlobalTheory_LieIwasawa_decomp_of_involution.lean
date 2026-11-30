-- Prove2me | Theorems.hex_99.hex_67.Thm_GlobalTheory_LieIwasawa_decomp_of_involution
-- name    : GlobalTheory.LieIwasawa.decomp_of_involution
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:42.353161+00:00
-- url     : https://prove2.me/theorems/9967db1a-d16c-495a-bcf8-f4e4bbfc11a5
-- title:
--   Lie Iwasawa: decomp of involution
-- statement:
--   The Lie Iwasawa construction uses the decomp of involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L67-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraVectorDecomposition.lean#L67-L139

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

theorem GlobalTheory.LieIwasawa.decomp_of_involution (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (hDD : D * D = 1)
    (x : Fin n → ℂ) (hx : star x ⬝ᵥ D *ᵥ x = 0) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ * D + D * X = 0) :
    ∃ (Z : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), Zᴴ = -Z ∧ Zᴴ * D + D * Z = 0 ∧
      (X - Z) *ᵥ x = c • x := by sorry
