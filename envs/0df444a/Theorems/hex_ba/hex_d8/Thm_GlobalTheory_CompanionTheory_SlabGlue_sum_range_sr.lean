-- Prove2me | Theorems.hex_ba.hex_d8.Thm_GlobalTheory_CompanionTheory_SlabGlue_sum_range_sr
-- name    : GlobalTheory.CompanionTheory.SlabGlue.sum_range_sr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:12.483131+00:00
-- url     : https://prove2.me/theorems/bad84058-01c4-5f72-94c7-036e506596a3
-- title:
--   Slab Glue: sum range sr
-- statement:
--   The Slab Glue construction uses the sum range sr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L116-L123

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

theorem GlobalTheory.CompanionTheory.SlabGlue.sum_range_sr {n : ℕ} (f : ℕ → ℝ) (x : Fin n → ℝ) :
    ∑ r ∈ Finset.range n, f r * sr x r = ∑ j : Fin (n - 1), f ((j : ℕ) + 1) * sr x ((j : ℕ) + 1) := by sorry
