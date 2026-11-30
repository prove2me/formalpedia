-- Prove2me | Theorems.hex_4c.hex_5c.Thm_GlobalTheory_DeterminantExpansion_det_mul_expand
-- name    : GlobalTheory.DeterminantExpansion.det_mul_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:02.079386+00:00
-- url     : https://prove2.me/theorems/4c5ce8ca-50b4-58d5-b448-a8ac025a769d
-- title:
--   Determinant Expansion: det mul expand
-- statement:
--   The Determinant Expansion construction uses the det mul expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMulExpandAlt.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMulExpandAlt.lean#L5-L19

import Mathlib
import Definitions.hex_aa.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMulExpandAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DeterminantExpansion

theorem GlobalTheory.DeterminantExpansion.det_mul_expand {V : Type} [inst : CommRing V] {m g : ℕ}
    (M : Matrix (Fin m) (Fin g) V) (C : Matrix (Fin g) (Fin m) V) :
    Matrix.det (M * C) =
      ∑ J : Fin m → Fin g, (∏ i : Fin m, M i (J i)) * Matrix.det (Matrix.submatrix C J id) := by sorry
