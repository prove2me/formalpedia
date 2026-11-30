-- Prove2me | Theorems.hex_68.hex_0a.Thm_GlobalTheory_CompanionTheory_PresSobA_MolDiff_exists_compact_support
-- name    : GlobalTheory.CompanionTheory.PresSobA.MolDiff.exists_compact_support
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:08.367907+00:00
-- url     : https://prove2.me/theorems/680ae536-55f0-57cf-89f1-2179323df73f
-- title:
--   Mol Diff: exists compact support
-- statement:
--   The Mol Diff construction uses the exists compact support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationDifferentiable.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationDifferentiable.lean#L43-L54

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_02.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.MolDiff
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresSobA.MolDiff.exists_compact_support {K B : Set (Mat n)} (hK : IsCompact K) (hKs : K ⊆ GLs n)
    (hB : IsCompact B) (hBs : B ⊆ GLs n) :
    ∃ S : Set (G n), IsCompact S ∧ ∀ z ∈ B, ∀ u : G n, z * (u⁻¹ : G n).val ∈ K → u ∈ S := by sorry
