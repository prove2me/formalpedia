-- Prove2me | Theorems.hex_4c.hex_c8.Thm_GlobalTheory_CompanionTheory_BigCell_continuous_lowU
-- name    : GlobalTheory.CompanionTheory.BigCell.continuous_lowU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:20.417732+00:00
-- url     : https://prove2.me/theorems/4cc8e599-6960-5bfb-80f3-238c07333367
-- title:
--   Big Cell: continuous low U
-- statement:
--   The Big Cell construction uses the continuous low U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L32-L35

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

theorem GlobalTheory.CompanionTheory.BigCell.continuous_lowU : Continuous (lowU : ℝ → M2 n) := by sorry
