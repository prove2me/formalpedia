-- Prove2me | Theorems.hex_cf.hex_df.Thm_GlobalTheory_DeterminantProductExpansion_main
-- name    : GlobalTheory.DeterminantProductExpansion.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:14.097069+00:00
-- url     : https://prove2.me/theorems/cfdfdbc6-d788-4ffd-a07b-ee09572c84a9
-- title:
--   Determinant Product Expansion: main
-- statement:
--   The Determinant Product Expansion construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMulExpand.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMulExpand.lean#L20-L21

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

theorem GlobalTheory.DeterminantProductExpansion.main : ∀ {R : Type} [inst : CommRing R] {i N : ℕ} (A : Matrix (Fin i) (Fin N) R) (B : Matrix (Fin N) (Fin i) R), Matrix.det (A * B) = ∑ f : Fin i → Fin N, (∏ a : Fin i, A a (f a)) * Matrix.det (Matrix.submatrix B f id) := by sorry
