-- Prove2me | Theorems.hex_8a.hex_24.Thm_GlobalTheory_DeterminantProductExpansion_det_mul_expand
-- name    : GlobalTheory.DeterminantProductExpansion.det_mul_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:30:43.542787+00:00
-- url     : https://prove2.me/theorems/8a24340d-197a-492c-a04f-d5e469915350
-- title:
--   Determinant Product Expansion: det mul expand
-- statement:
--   The Determinant Product Expansion construction uses the det mul expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMulExpand.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMulExpand.lean#L5-L18

import Mathlib
import Definitions.hex_26.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMulExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DeterminantProductExpansion

theorem GlobalTheory.DeterminantProductExpansion.det_mul_expand {R : Type} [CommRing R] {i N : ℕ} (A : Matrix (Fin i) (Fin N) R) (B : Matrix (Fin N) (Fin i) R) :
    Matrix.det (A * B) = ∑ f : Fin i → Fin N, (∏ a : Fin i, A a (f a)) * Matrix.det (Matrix.submatrix B f id) := by sorry
