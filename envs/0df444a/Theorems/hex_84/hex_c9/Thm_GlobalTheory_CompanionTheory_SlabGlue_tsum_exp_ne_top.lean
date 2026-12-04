-- Prove2me | Theorems.hex_84.hex_c9.Thm_GlobalTheory_CompanionTheory_SlabGlue_tsum_exp_ne_top
-- name    : GlobalTheory.CompanionTheory.SlabGlue.tsum_exp_ne_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:23.019104+00:00
-- url     : https://prove2.me/theorems/84c9b9ed-0110-55a8-9cde-7587413f4f20
-- title:
--   Slab Glue: tsum exp ne top
-- statement:
--   The Slab Glue construction uses the tsum exp ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L33-L38

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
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
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabGlue
open PositivityTheory.Rg.Rs.An

theorem GlobalTheory.CompanionTheory.SlabGlue.tsum_exp_ne_top {a : ℝ} (ha : a < 0) :
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (a * k)) ≠ ⊤ := by sorry
