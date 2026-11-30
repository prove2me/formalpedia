-- Prove2me | Theorems.hex_76.hex_1e.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_phi_bound
-- name    : GlobalTheory.CompanionTheory.SW.Core.ThetaBound.phi_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:52.384443+00:00
-- url     : https://prove2.me/theorems/761ea703-ae22-51f0-a6df-6497e6052fa4
-- title:
--   Theta Bound: phi bound
-- statement:
--   The Theta Bound construction uses the phi bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L108-L117

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_0b.hex_2f.Thm_Formalism_RankGapBounds_WeightedMeanData_phi_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.Core.ThetaBound.phi_bound {φ : (ι → A F) → ℂ} (hφ : SB φ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ N : ℕ, 0 < N ∧
      (∀ y, ‖φ y‖ ≤ C₀) ∧ ∀ y, φ y ≠ 0 → ∀ i, (N : A F) * y i ∈ Oh F := by sorry
