-- Prove2me | Theorems.hex_55.hex_bd.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_isOpen_GLs
-- name    : GlobalTheory.CompanionTheory.SobGL.Expand.isOpen_GLs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:09:36.491192+00:00
-- url     : https://prove2.me/theorems/55bddeb0-204b-42aa-8606-8b8a90305d0a
-- title:
--   Expand: is Open GLs
-- statement:
--   The Expand construction uses the is Open GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean#L50-L51

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Expand
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SobGL.Expand.isOpen_GLs : IsOpen (GLs n) := by sorry
