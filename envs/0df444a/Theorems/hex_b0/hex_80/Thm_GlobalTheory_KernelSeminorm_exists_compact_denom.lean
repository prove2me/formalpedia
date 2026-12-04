-- Prove2me | Theorems.hex_b0.hex_80.Thm_GlobalTheory_KernelSeminorm_exists_compact_denom
-- name    : GlobalTheory.KernelSeminorm.exists_compact_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:33:35.623297+00:00
-- url     : https://prove2.me/theorems/b08036b4-1c1b-55ef-bca3-26d365f520e7
-- title:
--   Kernel Seminorm: exists compact denom
-- statement:
--   The Kernel Seminorm construction uses the exists compact denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L65-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L65-L92

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.AdelicU.HeightProper
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.KernelSeminorm.exists_compact_denom : ∃ C : Set (AF F ⊗[F] E), IsCompact C ∧ ∀ H : HeightOneSpectrum (𝓞 F) → ℝ≥0,
    (∀ v, 1 ≤ H v) → (Function.mulSupport H).Finite → ∃ d : ℕ, 0 < d ∧ (d : ℝ≥0) ≤ ∏ᶠ v, H v ∧ ∀ z : AF F ⊗[F] E,
      Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) z = 0 → (∀ v, absFin F v (compFin F E v z) ≤ H v) →
      ∀ k : ℕ, k • d • z ∈ C := by sorry
