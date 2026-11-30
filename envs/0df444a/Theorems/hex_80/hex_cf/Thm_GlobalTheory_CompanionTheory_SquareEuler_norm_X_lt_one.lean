-- Prove2me | Theorems.hex_80.hex_cf.Thm_GlobalTheory_CompanionTheory_SquareEuler_norm_X_lt_one
-- name    : GlobalTheory.CompanionTheory.SquareEuler.norm_X_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:17.475196+00:00
-- url     : https://prove2.me/theorems/80cff1da-cecb-4d2c-8fc2-06f9bf00c93c
-- title:
--   Square Euler: norm X lt one
-- statement:
--   The Square Euler construction uses the norm X lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L25-L32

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
variable {M : ℕ} (c : DirichletCharacter ℂ M) {N : ℕ → ℂ} {s : ℂ}

theorem GlobalTheory.CompanionTheory.SquareEuler.norm_X_lt_one (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖c p * (p : ℂ) ^ (-s)‖ < 1 := by sorry
