-- Prove2me | Theorems.hex_52.hex_5e.Thm_GlobalTheory_CompanionTheory_BigCell_lowG_zero
-- name    : GlobalTheory.CompanionTheory.BigCell.lowG_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:26.193928+00:00
-- url     : https://prove2.me/theorems/525ea2a1-be9c-5d3f-a539-7d578cebf39d
-- title:
--   Big Cell: low G zero
-- statement:
--   The Big Cell construction uses the low G zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L29-L30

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

theorem GlobalTheory.CompanionTheory.BigCell.lowG_zero : (lowG 0 : GR n) = 1 := by sorry
