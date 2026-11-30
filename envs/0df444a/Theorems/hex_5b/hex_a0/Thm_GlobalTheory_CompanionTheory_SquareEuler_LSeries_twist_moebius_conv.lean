-- Prove2me | Theorems.hex_5b.hex_a0.Thm_GlobalTheory_CompanionTheory_SquareEuler_LSeries_twist_moebius_conv
-- name    : GlobalTheory.CompanionTheory.SquareEuler.LSeries_twist_moebius_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:20:03.311541+00:00
-- url     : https://prove2.me/theorems/5ba0cbeb-21ea-4a55-8c5e-ac68d6e0ca8e
-- title:
--   Square Euler: LSeries twist moebius conv
-- statement:
--   The Square Euler construction uses the LSeries twist moebius conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L64-L71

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

theorem GlobalTheory.CompanionTheory.SquareEuler.LSeries_twist_moebius_conv (hs : 1 < s.re) (hsum : LSeriesSummable N s) :
    L (↗c * ((↗μ : ℕ → ℂ) ⍟ N)) s = (L ↗c s)⁻¹ * L (↗c * N) s := by sorry
