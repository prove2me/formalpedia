-- Prove2me | Theorems.hex_a2.hex_d9.Thm_GlobalTheory_CompanionTheory_SiegelPoint_levi_inG
-- name    : GlobalTheory.CompanionTheory.SiegelPoint.levi_inG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:46:19.004037+00:00
-- url     : https://prove2.me/theorems/a2d9ea2f-83af-5c7b-90f6-72040afbb754
-- title:
--   Siegel Point: levi in G
-- statement:
--   The Siegel Point construction uses the levi in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDecompositionUpperHalfSpace.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDecompositionUpperHalfSpace.lean#L21-L29

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_df.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDecompositionUpperHalfSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelPoint
open Matrix PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelPoint.levi_inG (a D : Matrix (Fin n) (Fin n) ℂ) (h : aᴴ * D = 1) :
    InG (fromBlocks a 0 0 D : M2 n) := by sorry
