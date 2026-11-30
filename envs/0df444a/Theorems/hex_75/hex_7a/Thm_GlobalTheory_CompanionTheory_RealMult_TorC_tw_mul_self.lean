-- Prove2me | Theorems.hex_75.hex_7a.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_tw_mul_self
-- name    : GlobalTheory.CompanionTheory.RealMult.TorC.tw_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:07:20.952741+00:00
-- url     : https://prove2.me/theorems/757a56bc-5b1e-5139-9690-13b2cf411692
-- title:
--   Tor C: tw mul self
-- statement:
--   The Tor C construction uses the tw mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L160-L161

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_1c.hex_c0.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreApply
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Theorems.hex_4c.hex_6e.Thm_CompanionTheory_D_LK_Car_tw_mul_self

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

theorem GlobalTheory.CompanionTheory.RealMult.TorC.tw_mul_self (i j : Ix n) : tw i j * tw i j = 1 := by sorry
