-- Prove2me | Theorems.hex_55.hex_0f.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_support_denominator
-- name    : GlobalTheory.CompanionTheory.SW.ThetaSum.support_denominator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:09.734312+00:00
-- url     : https://prove2.me/theorems/550f3c0e-61e0-5d5d-87fa-a613f18e675a
-- title:
--   Theta Sum: support denominator
-- statement:
--   The Theta Sum construction uses the support denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L177-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L177-L195

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.ThetaSum.support_denominator {gf : Matrix ι ι (A F)} (hu : IsUnit gf.det) {φ : (ι → A F) → ℂ}
    (hφ : SB φ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ι → F, φ (gf *ᵥ fun j => algebraMap F (A F) (x j)) ≠ 0 →
      ∀ j, ∃ r : 𝓞 F, (r : F) = (N : F) * x j := by sorry
