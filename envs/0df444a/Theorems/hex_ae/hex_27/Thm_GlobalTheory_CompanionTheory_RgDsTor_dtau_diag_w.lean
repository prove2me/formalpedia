-- Prove2me | Theorems.hex_ae.hex_27.Thm_GlobalTheory_CompanionTheory_RgDsTor_dtau_diag_w
-- name    : GlobalTheory.CompanionTheory.RgDsTor.dtau_diag_w
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:58:17.728989+00:00
-- url     : https://prove2.me/theorems/ae27d889-2e25-566e-a960-59699c265a6e
-- title:
--   Rg Ds Tor: dtau diag w
-- statement:
--   The Rg Ds Tor construction uses the dtau diag w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusWeightDecomposition.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusWeightDecomposition.lean#L78-L88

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

theorem GlobalTheory.CompanionTheory.RgDsTor.dtau_diag_w {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (θ : Fin n → ℝ) :
    T.dτ (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) T.w =
      (((∑ a, Λ a * θ a : ℝ) : ℂ) * Complex.I) • T.w := by sorry
