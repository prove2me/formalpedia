-- Prove2me | Theorems.hex_ce.hex_fd.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_tw_swap
-- name    : GlobalTheory.CompanionTheory.RealMult.TorC.tw_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:07:23.58546+00:00
-- url     : https://prove2.me/theorems/cefda74a-9c76-5874-9cf6-720f2ded9511
-- title:
--   Tor C: tw swap
-- statement:
--   The Tor C construction uses the tw swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L163-L168

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_1c.hex_c0.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreApply
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Theorems.hex_cb.hex_ff.Thm_CompanionTheory_D_LK_Car_tw_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.TorC
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.TorC.tw_swap {i j : Ix n} (h : i ≠ j) : tw j i = -tw i j := by sorry
