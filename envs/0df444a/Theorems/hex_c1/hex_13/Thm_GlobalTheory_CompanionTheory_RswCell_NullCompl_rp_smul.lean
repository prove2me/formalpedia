-- Prove2me | Theorems.hex_c1.hex_13.Thm_GlobalTheory_CompanionTheory_RswCell_NullCompl_rp_smul
-- name    : GlobalTheory.CompanionTheory.RswCell.NullCompl.rp_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:35:49.160083+00:00
-- url     : https://prove2.me/theorems/c113dddd-9600-5cc1-8cf3-864cc331fe71
-- title:
--   Null Compl: rp smul
-- statement:
--   The Null Compl construction uses the rp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean#L20-L24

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

theorem GlobalTheory.CompanionTheory.RswCell.NullCompl.rp_smul (P : Subgroup G) (x : G) (q : G ⧸ P) : ∃ p ∈ P, rp (x⁻¹ • q) = p * (rp q * x) := by sorry
