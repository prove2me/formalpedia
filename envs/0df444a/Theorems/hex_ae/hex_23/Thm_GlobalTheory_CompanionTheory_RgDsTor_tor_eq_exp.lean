-- Prove2me | Theorems.hex_ae.hex_23.Thm_GlobalTheory_CompanionTheory_RgDsTor_tor_eq_exp
-- name    : GlobalTheory.CompanionTheory.RgDsTor.tor_eq_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:58:12.946209+00:00
-- url     : https://prove2.me/theorems/ae230cb2-2c12-5882-867d-61f51e8ac816
-- title:
--   Rg Ds Tor: tor eq exp
-- statement:
--   The Rg Ds Tor construction uses the tor eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusWeightDecomposition.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusWeightDecomposition.lean#L30-L36

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_59.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OneParam
import Definitions.hex_1f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusWeightDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDsTor
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW PositivityTheory.RgDs.K
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgDsTor.tor_eq_exp (θ : Fin n → ℝ) :
    tor θ = NormedSpace.exp (((1 : ℝ) : ℂ) • Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) := by sorry
