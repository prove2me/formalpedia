-- Prove2me | Theorems.hex_d7.hex_c8.Thm_GlobalTheory_CompanionTheory_TorusSymbol_lop_sum
-- name    : GlobalTheory.CompanionTheory.TorusSymbol.lop_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:59:11.632367+00:00
-- url     : https://prove2.me/theorems/d7c8e3c7-06ba-5fff-9895-85f23e2b3fba
-- title:
--   Torus Symbol: lop sum
-- statement:
--   The Torus Symbol construction uses the lop sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BetaWeightOfTorusFacts.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BetaWeightOfTorusFacts.lean#L54-L65

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_d3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BetaWeightOfTorusFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusSymbol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.TorusSymbol.lop_sum (Y : Matrix (Fin n) (Fin n) ℂ) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ → ℂ) (hf : ∀ i, f i ∈ OmF n) :
    lop Y (∑ i ∈ s, f i) = ∑ i ∈ s, lop Y (f i) := by sorry
