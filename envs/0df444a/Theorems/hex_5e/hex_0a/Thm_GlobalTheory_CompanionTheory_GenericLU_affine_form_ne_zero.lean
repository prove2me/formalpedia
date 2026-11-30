-- Prove2me | Theorems.hex_5e.hex_0a.Thm_GlobalTheory_CompanionTheory_GenericLU_affine_form_ne_zero
-- name    : GlobalTheory.CompanionTheory.GenericLU.affine_form_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:24.939808+00:00
-- url     : https://prove2.me/theorems/5e0a661c-e63b-41b6-8a92-44cae5d023a4
-- title:
--   Generic LU: affine form ne zero
-- statement:
--   The Generic LU construction uses the affine form ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericLuDecompositionUnique.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericLuDecompositionUnique.lean#L7-L30

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericLuDecompositionUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenericLU

theorem GlobalTheory.CompanionTheory.GenericLU.affine_form_ne_zero {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (a : K) (b : Fin n → K) (x : Fin n → L) (hx : AlgebraicIndependent K x)
    (hab : a ≠ 0 ∨ ∃ j, b j ≠ 0) :
    algebraMap K L a + ∑ j, algebraMap K L (b j) * x j ≠ 0 := by sorry
