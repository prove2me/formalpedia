-- Prove2me | Theorems.hex_a6.hex_0b.Thm_GlobalTheory_GaussPairing_norm_integrand_le
-- name    : GlobalTheory.GaussPairing.norm_integrand_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:11.37332+00:00
-- url     : https://prove2.me/theorems/a60b3c51-5ef9-5932-b8ee-a1ab05dc6e13
-- title:
--   Gauss Pairing: norm integrand le
-- statement:
--   The Gauss Pairing construction uses the norm integrand le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L82-L92

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
omit [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.GaussPairing.norm_integrand_le {B : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ} (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2))
    (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (x : V) :
    ‖Complex.exp (B x x) * diagProd ys x‖ ≤
      (ys.map (‖·‖)).prod * (‖x‖ ^ (2 * ys.length) * Real.exp (-ε * ‖x‖ ^ 2)) := by sorry
