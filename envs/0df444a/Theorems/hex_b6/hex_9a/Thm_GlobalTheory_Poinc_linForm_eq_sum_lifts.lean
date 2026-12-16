-- Prove2me | Theorems.hex_b6.hex_9a.Thm_GlobalTheory_Poinc_linForm_eq_sum_lifts
-- name    : GlobalTheory.Poinc.linForm_eq_sum_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:04:53.015151+00:00
-- url     : https://prove2.me/theorems/b69a76aa-f9c6-5b93-88eb-5aca9fadc3de
-- title:
--   Poinc: lin Form eq sum lifts
-- statement:
--   The Poinc construction uses the lin Form eq sum lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormSymmBilinEqSumLiftsOdd.lean#L70-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormSymmBilinEqSumLiftsOdd.lean#L70-L99

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormBilinFormsEqSumMinimiserValues
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormSymmBilinEqSumLiftsOdd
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
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.linForm_eq_sum_lifts : ∀ (Y : Type) [AddCommGroup Y] (n N : ℕ) [NeZero N], 3 ≤ N → Odd N →
    ∀ (eb : Y ≃ₗ[ℤ] (Fin n → ℤ)) (μ : (Fin n → ZMod N) → Y), (∀ cl i, ((eb (μ cl) i : ℤ) : ZMod N) = cl i) →
    ∀ ℓ : LinearMap.BilinForm ℤ Y →ₗ[ℤ] ℤ, ∃ (D : ℕ) (ν : (Fin n → ZMod N) → ℤ), 0 < D ∧
      ∀ b : LinearMap.BilinForm ℤ Y, (∀ x y, b x y = b y x) → (D : ℤ) * ℓ b = ∑ cl, ν cl * b (μ cl) (μ cl) := by sorry
