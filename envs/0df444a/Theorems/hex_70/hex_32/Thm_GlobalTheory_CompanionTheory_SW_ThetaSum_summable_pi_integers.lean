-- Prove2me | Theorems.hex_70.hex_32.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_summable_pi_integers
-- name    : GlobalTheory.CompanionTheory.SW.ThetaSum.summable_pi_integers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:12:57.127291+00:00
-- url     : https://prove2.me/theorems/70321591-bb70-52f8-a30e-5cf6444300cb
-- title:
--   Theta Sum: summable pi integers
-- statement:
--   The Theta Sum construction uses the summable pi integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L38-L52

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum

theorem GlobalTheory.CompanionTheory.SW.ThetaSum.summable_pi_integers (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] {a : ℝ}
    (ha : 0 < a) :
    Summable fun r : ι → 𝓞 F =>
      Real.exp (-a * ∑ j, ∑ w : InfinitePlace F, (w (r j : F)) ^ 2) := by sorry
