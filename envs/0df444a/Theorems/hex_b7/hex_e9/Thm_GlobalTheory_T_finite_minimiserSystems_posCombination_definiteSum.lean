-- Prove2me | Theorems.hex_b7.hex_e9.Thm_GlobalTheory_T_finite_minimiserSystems_posCombination_definiteSum
-- name    : GlobalTheory.T.finite_minimiserSystems_posCombination_definiteSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:09.503616+00:00
-- url     : https://prove2.me/theorems/b7e92808-ee5b-5976-8259-c23d4d62c626
-- title:
--   T: finite minimiser Systems pos Combination definite Sum
-- statement:
--   The T construction uses the finite minimiser Systems pos Combination definite Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinimiserSystemsPosCombinationDefiniteSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinimiserSystemsPosCombinationDefiniteSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsPosCombinationDefiniteSum
import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_82.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsPosCombinationDefiniteSumStatement
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan GlobalTheory.LocM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_minimiserSystems_posCombination_definiteSum : ∀ (Y : Type) [AddCommGroup Y] (n N : ℕ) [NeZero N] (eb : Y ≃ₗ[ℤ] (Fin n → ℤ)) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ Y), (∀ j x y, γ j x y = γ j y x) → (∀ j y, 0 ≤ γ j y y) → (∀ x, x ≠ 0 → 0 < ∑ j, γ j x x) → ∃ S : Finset ((Fin n → ZMod N) → Y), ∀ (b : LinearMap.BilinForm ℤ Y) (k : ℕ) (cf : Fin m → ℕ), 0 < k → (∀ j, 0 < cf j) → k • b = ∑ j, cf j • γ j → ∀ μ : (Fin n → ZMod N) → Y, (∀ cl i, ((eb (μ cl) i : ℤ) : ZMod N) = cl i) → (∀ cl (α : Y), (∀ i, ((eb α i : ℤ) : ZMod N) = cl i) → b (μ cl) (μ cl) ≤ b α α) → μ ∈ S := by sorry
