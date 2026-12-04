-- Prove2me | Theorems.hex_6e.hex_18.Thm_GlobalTheory_KernelSeminorm_l2O_foldl_dvL_le_pow_mul_sobO
-- name    : GlobalTheory.KernelSeminorm.l2O_foldl_dvL_le_pow_mul_sobO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:59.025299+00:00
-- url     : https://prove2.me/theorems/6e181926-f3b0-597e-8fa6-31be4ab4fba7
-- title:
--   Kernel Seminorm: l2 O foldl dv L le pow mul sob O
-- statement:
--   The Kernel Seminorm construction uses the l2 O foldl dv L le pow mul sob O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L242-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L242-L262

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}

theorem GlobalTheory.KernelSeminorm.l2O_foldl_dvL_le_pow_mul_sobO (hc : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {ρ : ℝ≥0} (p : ℕ) : ∀ (l : List (RW T S)), l.length ≤ p →
    (∀ z ∈ l, ‖z‖ ≤ ρ) → ∀ m : thetaSub ψ S T, l2O μ 𝓕 (l.foldl (fun m z => dvL hc hψ S T z m) m).1 ≤
      ((1 + Fintype.card (D.what₂.Tau × Fin T.rank × Fin S.rank × Bool) * ρ : ℝ≥0) : ℝ≥0∞) ^ p * sobO ψ θ μ 𝓕 p m.1 := by sorry
