-- Prove2me | Theorems.hex_c1.hex_78.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_normOne_height_le
-- name    : GlobalTheory.CompanionTheory.HtKernel.isCompact_normOne_height_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:23:49.765581+00:00
-- url     : https://prove2.me/theorems/c1785553-051c-5eaa-9688-ce83eb1b79f7
-- title:
--   Ht Kernel: is Compact norm One height le
-- statement:
--   The Ht Kernel construction uses the is Compact norm One height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L297-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L297-L299

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel

theorem GlobalTheory.CompanionTheory.HtKernel.isCompact_normOne_height_le (K : Type) [Field K] [NumberField K] (n : ℕ) (Y : ℝ) :
    IsCompact {g : G1 K n | AutomorphicForm.height (g : AdelicGLn.AdelicGL K n) ≤ Y} := by sorry
