-- Prove2me | Theorems.hex_c4.hex_32.Thm_GlobalTheory_CompanionTheory_BigCell_lower_mul_lowG
-- name    : GlobalTheory.CompanionTheory.BigCell.lower_mul_lowG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:48:09.129589+00:00
-- url     : https://prove2.me/theorems/c43227dc-c98a-5844-95fd-2678fd7c0f79
-- title:
--   Big Cell: lower mul low G
-- statement:
--   The Big Cell construction uses the lower mul low G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L107-L112

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_9e.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLowG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.BigCell.lower_mul_lowG (y : GR n) (t : ℝ) :
    (mR (y * lowG t)).toBlocks₂₁ = (mR y).toBlocks₂₁ + (t : ℂ) • (mR y).toBlocks₂₂ := by sorry
