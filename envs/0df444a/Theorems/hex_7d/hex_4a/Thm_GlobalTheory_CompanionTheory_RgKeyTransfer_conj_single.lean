-- Prove2me | Theorems.hex_7d.hex_4a.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_conj_single
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.conj_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:41.910728+00:00
-- url     : https://prove2.me/theorems/7d4a48ba-34b2-509a-b839-db23d0592b4b
-- title:
--   Rg Key Transfer: conj single
-- statement:
--   The Rg Key Transfer construction uses the conj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L125-L131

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

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.conj_single {ε : Fin n → Bool} (k : KG ε) (p : Fin n × Fin n) :
    toMK k⁻¹ * Matrix.single p.1 p.2 (1 : ℂ) * toMK k =
      ∑ q : Fin n × Fin n, adC (toMK k⁻¹) p q • Matrix.single q.1 q.2 (1 : ℂ) := by sorry
