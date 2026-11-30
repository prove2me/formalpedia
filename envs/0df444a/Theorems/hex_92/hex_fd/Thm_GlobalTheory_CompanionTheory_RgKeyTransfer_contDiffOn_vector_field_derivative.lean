-- Prove2me | Theorems.hex_92.hex_fd.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_contDiffOn_vector_field_derivative
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.contDiffOn_vector_field_derivative
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:42.247152+00:00
-- url     : https://prove2.me/theorems/92fd0073-21e7-5596-914c-83ec84ebfec1
-- title:
--   Rg Key Transfer: cont Diff On vector field derivative
-- statement:
--   The Rg Key Transfer construction uses the cont Diff On vector field derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L24-L30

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

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.contDiffOn_vector_field_derivative (Y : Fin n → Fin n → ℂ) (F : (Fin n → Fin n → ℂ) → ℂ) (S : Set (Fin n → Fin n → ℂ))
    (hS : IsOpen S) (hF : ContDiffOn ℂ ⊤ F S) :
    ContDiffOn ℂ ⊤ (fun z => -(fderiv ℂ F z (PsW.mmul Y z))) S := by sorry
