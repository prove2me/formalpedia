-- Prove2me | Theorems.hex_56.hex_5e.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_sum_swap
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.sum_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:51.559714+00:00
-- url     : https://prove2.me/theorems/565e7ac1-ae65-5465-aa25-ce3109a682b2
-- title:
--   Rg Key Transfer: sum swap
-- statement:
--   The Rg Key Transfer construction uses the sum swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L149-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L149-L154

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.sum_swap {ι : Type*} [Fintype ι] (A : ι → ι → ℂ) (B C : ι → ℂ) :
    ∑ w', (∑ w, A w w' * B w) * C w' = ∑ w, B w * ∑ w', A w w' * C w' := by sorry
