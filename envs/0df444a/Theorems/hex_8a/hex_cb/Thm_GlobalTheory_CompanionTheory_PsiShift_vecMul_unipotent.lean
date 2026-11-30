-- Prove2me | Theorems.hex_8a.hex_cb.Thm_GlobalTheory_CompanionTheory_PsiShift_vecMul_unipotent
-- name    : GlobalTheory.CompanionTheory.PsiShift.vecMul_unipotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:42.972872+00:00
-- url     : https://prove2.me/theorems/8acb206f-a043-4718-b589-d6e2c91d5d67
-- title:
--   Psi Shift: vec Mul unipotent
-- statement:
--   The Psi Shift construction uses the vec Mul unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralAddRightMulChar.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralAddRightMulChar.lean#L22-L25

import Mathlib
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiShift

theorem GlobalTheory.CompanionTheory.PsiShift.vecMul_unipotent {R : Type*} [CommRing R] (h y x : R) :
    ![h, h * y] ᵥ* !![1, x; 0, 1] = ![h, h * (y + x)] := by sorry
