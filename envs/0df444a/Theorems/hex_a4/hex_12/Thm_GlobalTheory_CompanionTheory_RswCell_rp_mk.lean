-- Prove2me | Theorems.hex_a4.hex_12.Thm_GlobalTheory_CompanionTheory_RswCell_rp_mk
-- name    : GlobalTheory.CompanionTheory.RswCell.rp_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:37.788497+00:00
-- url     : https://prove2.me/theorems/a412f4b6-82b3-5ccd-bdf0-7ddb30897263
-- title:
--   Rsw Cell: rp mk
-- statement:
--   The Rsw Cell construction uses the rp mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFormulaOfInvM.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFormulaOfInvM.lean#L15-L19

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

theorem GlobalTheory.CompanionTheory.RswCell.rp_mk (P : Subgroup G) (g : G) : ∃ p ∈ P, rp (QuotientGroup.mk g : G ⧸ P) = p * g⁻¹ := by sorry
