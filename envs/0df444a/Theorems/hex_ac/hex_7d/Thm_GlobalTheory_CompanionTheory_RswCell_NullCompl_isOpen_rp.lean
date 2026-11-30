-- Prove2me | Theorems.hex_ac.hex_7d.Thm_GlobalTheory_CompanionTheory_RswCell_NullCompl_isOpen_rp
-- name    : GlobalTheory.CompanionTheory.RswCell.NullCompl.isOpen_rp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:07.832052+00:00
-- url     : https://prove2.me/theorems/ac7d3143-d5fb-5479-a84c-6b23b7ed71e3
-- title:
--   Null Compl: is Open rp
-- statement:
--   The Null Compl construction uses the is Open rp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean#L28-L44

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_f1.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NullCOfInvM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCell GlobalTheory.CompanionTheory.RswCell.NullCompl
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G]
variable [TopologicalSpace G]

theorem GlobalTheory.CompanionTheory.RswCell.NullCompl.isOpen_rp [IsTopologicalGroup G] (P : Subgroup G) {Ω : Set G} (hΩ : IsOpen Ω)
    (hP : ∀ p ∈ P, ∀ x ∈ Ω, p * x ∈ Ω) : IsOpen {q : G ⧸ P | rp q ∈ Ω} := by sorry
