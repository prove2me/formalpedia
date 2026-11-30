-- Prove2me | Theorems.hex_74.hex_81.Thm_GlobalTheory_CompanionTheory_RswCell_isOpen_bar
-- name    : GlobalTheory.CompanionTheory.RswCell.isOpen_bar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:30.05368+00:00
-- url     : https://prove2.me/theorems/7481222a-544b-5f14-a0fb-875941a9f2e0
-- title:
--   Rsw Cell: is Open bar
-- statement:
--   The Rsw Cell construction uses the is Open bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFormulaOfInvM.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFormulaOfInvM.lean#L44-L59

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_2a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFormulaOfInvM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCell
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompanionTheory.RswCell.isOpen_bar [IsTopologicalGroup G] {N : Type} [TopologicalSpace N] {P : Subgroup G} {Ω : Set G}
    {τ : G → N} (hΩ : IsOpen Ω) (hl : ∀ p ∈ P, ∀ x ∈ Ω, p * x ∈ Ω ∧ τ (p * x) = τ x)
    (hτ : ContinuousOn τ Ω) {U : Set N} (hU : IsOpen U) :
    IsOpen {q : G ⧸ P | rp q ∈ Ω ∧ τ (rp q) ∈ U} := by sorry
