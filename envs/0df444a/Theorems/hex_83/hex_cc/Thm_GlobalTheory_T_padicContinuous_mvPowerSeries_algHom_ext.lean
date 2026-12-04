-- Prove2me | Theorems.hex_83.hex_cc.Thm_GlobalTheory_T_padicContinuous_mvPowerSeries_algHom_ext
-- name    : GlobalTheory.T.padicContinuous_mvPowerSeries_algHom_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:39:57.654412+00:00
-- url     : https://prove2.me/theorems/83cc5583-67a5-50d5-b79d-3e17dfaa1dfa
-- title:
--   T: padic Continuous mv Power Series alg Hom ext
-- statement:
--   The T construction uses the padic Continuous mv Power Series alg Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousMvPowerSeriesAlgHomExtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousMvPowerSeriesAlgHomExtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousMvPowerSeriesAlgHomExt
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_17.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousMvPowerSeriesAlgHomExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicContinuous_mvPowerSeries_algHom_ext : ∀ (p : ℕ) (O : Type) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O] (σ : Type) [Finite σ] (A : Type) [CommRing A] [Algebra O A] [Module.Finite O A] [Module.Projective O A] (F F' : MvPowerSeries σ O →ₐ[O] A), (∀ i, F (X i) = F' (X i)) → (∀ m : ℕ, ∃ N : ℕ, ∀ f, (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) → (p : A) ^ m ∣ F f) → (∀ m : ℕ, ∃ N : ℕ, ∀ f, (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) → (p : A) ^ m ∣ F' f) → F = F' := by sorry
