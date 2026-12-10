-- Prove2me | Theorems.hex_ac.hex_15.Thm_GlobalTheory_CompanionTheory_HopfLe_PrismComb_stepMap_top
-- name    : GlobalTheory.CompanionTheory.HopfLe.PrismComb.stepMap_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:59:40.15136+00:00
-- url     : https://prove2.me/theorems/ac1567c1-269f-598c-a115-444e43179785
-- title:
--   Prism Comb: step Map top
-- statement:
--   The Prism Comb construction uses the step Map top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValSuccAbove.lean#L85-L89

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

theorem GlobalTheory.CompanionTheory.HopfLe.PrismComb.stepMap_top (q : ℕ) : stepMap q (q + 2) = cst (q + 1) 0 := by sorry
