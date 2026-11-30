-- Prove2me | Theorems.hex_b5.hex_77.Thm_GlobalTheory_CompanionTheory_TorusSymbol_lop_smul
-- name    : GlobalTheory.CompanionTheory.TorusSymbol.lop_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:59:09.098307+00:00
-- url     : https://prove2.me/theorems/b57744bb-78d8-5fa8-8765-ea1efe301835
-- title:
--   Torus Symbol: lop smul
-- statement:
--   The Torus Symbol construction uses the lop smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BetaWeightOfTorusFacts.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BetaWeightOfTorusFacts.lean#L43-L52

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

theorem GlobalTheory.CompanionTheory.TorusSymbol.lop_smul (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) {F : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hF : F ∈ OmF n) : lop Y (s • F) = s • lop Y F := by sorry
