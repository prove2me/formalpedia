-- Prove2me | Theorems.hex_86.hex_97.Thm_GlobalTheory_CompanionTheory_RswCell_NullCompl_rp_mk_inv
-- name    : GlobalTheory.CompanionTheory.RswCell.NullCompl.rp_mk_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:07.291656+00:00
-- url     : https://prove2.me/theorems/8697664c-94c6-5bcb-8dc1-90767894aba6
-- title:
--   Null Compl: rp mk inv
-- statement:
--   The Null Compl construction uses the rp mk inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean#L15-L18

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

theorem GlobalTheory.CompanionTheory.RswCell.NullCompl.rp_mk_inv (P : Subgroup G) (g : G) : ∃ p ∈ P, rp (P := P) (((g⁻¹ : G)) : G ⧸ P) = p * g := by sorry
