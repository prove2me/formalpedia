-- Prove2me | Theorems.hex_96.hex_b9.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_lop_add
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.lop_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:36.914154+00:00
-- url     : https://prove2.me/theorems/96b94cc9-0fc1-5786-bb61-1513f99f7581
-- title:
--   Rg Key Transfer: lop add
-- statement:
--   The Rg Key Transfer construction uses the lop add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L41-L49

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

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.lop_add (Y : Matrix (Fin n) (Fin n) ℂ) {F G : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n)
    (hG : G ∈ OmF n) : lop Y (F + G) = lop Y F + lop Y G := by sorry
