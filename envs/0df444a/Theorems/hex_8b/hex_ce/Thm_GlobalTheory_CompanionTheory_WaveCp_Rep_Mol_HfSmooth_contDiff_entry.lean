-- Prove2me | Theorems.hex_8b.hex_ce.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_Mol_HfSmooth_contDiff_entry
-- name    : GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.contDiff_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:49:36.924533+00:00
-- url     : https://prove2.me/theorems/8bceb15f-127e-5dc2-8246-cc2e4289ce0d
-- title:
--   Hf Smooth: cont Diff entry
-- statement:
--   The Hf Smooth construction uses the cont Diff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffAdjugateEntry.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffAdjugateEntry.lean#L15-L16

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

theorem GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.contDiff_entry {n : ℕ} (i j : Fin n) : ContDiff ℝ ∞ (fun y : Mat n => y i j) := by sorry
