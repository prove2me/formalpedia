-- Prove2me | Theorems.hex_5e.hex_6e.Thm_GlobalTheory_CompanionTheory_SlabGlue_y_bound
-- name    : GlobalTheory.CompanionTheory.SlabGlue.y_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:38:24.550292+00:00
-- url     : https://prove2.me/theorems/5e6ea754-1fb2-52af-a07a-6c52b90ecc5c
-- title:
--   Slab Glue: y bound
-- statement:
--   The Slab Glue construction uses the y bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L73-L93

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

theorem GlobalTheory.CompanionTheory.SlabGlue.y_bound {n : ℕ} (y : Fin n → ℝ) (hl : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ y i ∧ y i ≤ 1)
    (hd : ∀ j : Fin (n - 1), 0 ≤ sr y ((j : ℕ) + 1) ∧ sr y ((j : ℕ) + 1) ≤ 1) :
    ∀ (d : ℕ) (i : Fin n), (i : ℕ) + 1 + d = n → 0 ≤ y i ∧ y i ≤ d + 1 := by sorry
