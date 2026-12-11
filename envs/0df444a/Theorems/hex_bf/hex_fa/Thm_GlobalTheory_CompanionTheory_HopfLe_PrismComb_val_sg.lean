-- Prove2me | Theorems.hex_bf.hex_fa.Thm_GlobalTheory_CompanionTheory_HopfLe_PrismComb_val_sg
-- name    : GlobalTheory.CompanionTheory.HopfLe.PrismComb.val_sg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:53:03.256924+00:00
-- url     : https://prove2.me/theorems/bffafe71-a947-50ac-9c73-5a0a28747341
-- title:
--   Prism Comb: val sg
-- statement:
--   The Prism Comb construction uses the val sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L36-L38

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

theorem GlobalTheory.CompanionTheory.HopfLe.PrismComb.val_sg (q : ℕ) (i : Fin (q + 1)) (x : Fin (q + 2)) :
    ((sg q i x : Fin (q + 1)) : ℕ) = if (i : ℕ) < x then (x : ℕ) - 1 else x := by sorry
