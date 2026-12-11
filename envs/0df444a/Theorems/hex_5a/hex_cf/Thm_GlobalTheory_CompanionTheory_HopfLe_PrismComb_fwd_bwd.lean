-- Prove2me | Theorems.hex_5a.hex_cf.Thm_GlobalTheory_CompanionTheory_HopfLe_PrismComb_fwd_bwd
-- name    : GlobalTheory.CompanionTheory.HopfLe.PrismComb.fwd_bwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:53:08.548915+00:00
-- url     : https://prove2.me/theorems/5acf8343-b74f-50d9-9437-cdc3a70c07e0
-- title:
--   Prism Comb: fwd bwd
-- statement:
--   The Prism Comb construction uses the fwd bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L139-L142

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

theorem GlobalTheory.CompanionTheory.HopfLe.PrismComb.fwd_bwd (q : ℕ) (p : Fin (q + 1) × Fin (q + 2)) : fwd q (bwd q p) = p := by sorry
