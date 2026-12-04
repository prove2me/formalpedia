-- Prove2me | Theorems.hex_bd.hex_a8.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_Mol_Hw_contDiffOn
-- name    : GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.Hw_contDiffOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:56:16.926601+00:00
-- url     : https://prove2.me/theorems/bda80365-14dd-5ce7-8a2f-2854736339fe
-- title:
--   Mol: Hw cont Diff On
-- statement:
--   The Mol construction uses the Hw cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LdpContDiffOn.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LdpContDiffOn.lean#L42-L46

import Mathlib
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Definitions.hex_1b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LdpContDiffOn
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
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.Hw_contDiffOn (w : List (Bool × Fin n × Fin n)) {K : Mat n × Mat n → V} (hK : ContDiffOn ℝ ∞ K (Dm n)) :
    ContDiffOn ℝ ∞ (Hw w K) (Dm n) := by sorry
