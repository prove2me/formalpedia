-- Prove2me | Theorems.hex_59.hex_f9.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_Mol_HfSmooth_contDiff_det
-- name    : GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.contDiff_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:04:23.749061+00:00
-- url     : https://prove2.me/theorems/59f90855-ea6e-5d16-8ba3-594f08f1c816
-- title:
--   Hf Smooth: cont Diff det
-- statement:
--   The Hf Smooth construction uses the cont Diff det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffAdjugateEntry.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffAdjugateEntry.lean#L18-L22

import Mathlib
import Definitions.hex_1b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LdpContDiffOn
import Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth

theorem GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.contDiff_det {n : ℕ} {M : Mat n → Mat n} (hM : ∀ i j, ContDiff ℝ ∞ (fun y => M y i j)) :
    ContDiff ℝ ∞ (fun y => (M y).det) := by sorry
