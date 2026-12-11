-- Prove2me | Theorems.hex_58.hex_78.Thm_GlobalTheory_CompanionTheory_HopfLe_PrismComb_bwd_fwd
-- name    : GlobalTheory.CompanionTheory.HopfLe.PrismComb.bwd_fwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:53:29.101346+00:00
-- url     : https://prove2.me/theorems/58786571-a69c-54d5-b443-cf8d9eef2604
-- title:
--   Prism Comb: bwd fwd
-- statement:
--   The Prism Comb construction uses the bwd fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L134-L137

import Mathlib
import Definitions.hex_08.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialActionSecondFactor
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory.CatCoh MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx GlobalTheory.CompanionTheory.HopfLe
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe GlobalTheory.CompanionTheory.HopfLe.PrismComb

theorem GlobalTheory.CompanionTheory.HopfLe.PrismComb.bwd_fwd (q : ℕ) (p : Fin (q + 2) × Fin (q + 1)) : bwd q (fwd q p) = p := by sorry
