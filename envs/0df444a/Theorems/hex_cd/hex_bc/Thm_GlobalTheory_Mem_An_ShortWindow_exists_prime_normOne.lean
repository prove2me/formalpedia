-- Prove2me | Theorems.hex_cd.hex_bc.Thm_GlobalTheory_Mem_An_ShortWindow_exists_prime_normOne
-- name    : GlobalTheory.Mem.An.ShortWindow.exists_prime_normOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:20.363852+00:00
-- url     : https://prove2.me/theorems/cdbc4403-721e-5eb7-969d-94570bb4cc09
-- title:
--   Short Window: exists prime norm One
-- statement:
--   The Short Window construction uses the exists prime norm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeNormOneShortInterval.lean#L41-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeNormOneShortInterval.lean#L41-L164

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeNormOneShortInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ShortWindow

theorem GlobalTheory.Mem.An.ShortWindow.exists_prime_normOne : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∀ cs CY : ℝ, 0 < cs → 0 < CY → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n q d g₁ g₂ m : ℕ, 1 ≤ n → Rowq x eps n q d → 1 ≤ g₁ → 1 ≤ g₂ → Real.log g₁ ≤ CY * x ^ eps → Real.log g₂ ≤ CY * x ^ eps → x ^ ((1 : ℝ) / 3) ≤ m → ∀ W Ts : ℝ, 1 ≤ W → W ≤ x ^ (12 : ℝ) → 0 < Ts → cs * m * x ^ eps ≤ Real.log Ts → ∃ T : ℕ, T.Prime ∧ Ts < T ∧ (T : ℝ) ≤ (1 + 1 / W) * Ts ∧ NormOne d (4 * n * q * d * (g₁ * g₂) ^ 2) T := by sorry
