-- Prove2me | Theorems.hex_a6.hex_3d.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_sum_wtB
-- name    : GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.sum_wtB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:31.085317+00:00
-- url     : https://prove2.me/theorems/a63d92a0-e388-52f9-bd47-454c107e64cd
-- title:
--   Short Second Weights: sum wt B
-- statement:
--   The Short Second Weights construction uses the sum wt B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L162-L173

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

theorem GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.sum_wtB (B : Finset (Fin n × Fin n)) (f : Fin n → ℝ) :
    ∑ c, f c * wtB B c = ∑ p ∈ B, (f p.1 - f p.2) := by sorry
