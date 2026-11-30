-- Prove2me | Theorems.hex_d4.hex_90.Thm_GlobalTheory_CompanionTheory_SquareEuler_natCast_pow_cpow
-- name    : GlobalTheory.CompanionTheory.SquareEuler.natCast_pow_cpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:32.938152+00:00
-- url     : https://prove2.me/theorems/d490de05-692e-4808-88a1-b69b9238c431
-- title:
--   Square Euler: nat Cast pow cpow
-- statement:
--   The Square Euler construction uses the nat Cast pow cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L8-L13

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareEuler

theorem GlobalTheory.CompanionTheory.SquareEuler.natCast_pow_cpow (p e : ℕ) (s : ℂ) :
    (((p ^ e : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ e := by sorry
