-- Prove2me | Theorems.hex_c4.hex_55.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_cyc_le
-- name    : GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.cyc_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:25.228068+00:00
-- url     : https://prove2.me/theorems/c45509fb-a031-58af-8606-2ecf61924551
-- title:
--   Short Second Weights: cyc le
-- statement:
--   The Short Second Weights construction uses the cyc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L65-L70

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.cyc_le {t : Fin n → Fin n → ℝ} (h : IsT t) {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    cyc t a b c ≤ 1 := by sorry
