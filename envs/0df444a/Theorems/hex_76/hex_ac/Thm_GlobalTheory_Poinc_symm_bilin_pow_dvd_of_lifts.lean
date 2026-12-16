-- Prove2me | Theorems.hex_76.hex_ac.Thm_GlobalTheory_Poinc_symm_bilin_pow_dvd_of_lifts
-- name    : GlobalTheory.Poinc.symm_bilin_pow_dvd_of_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:55.64832+00:00
-- url     : https://prove2.me/theorems/76ac0a72-12a0-5c1d-a27b-3473c34cd2a9
-- title:
--   Poinc: symm bilin pow dvd of lifts
-- statement:
--   The Poinc construction uses the symm bilin pow dvd of lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormSymmBilinEqSumLiftsOdd.lean#L8-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormSymmBilinEqSumLiftsOdd.lean#L8-L57

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormBilinFormsEqSumMinimiserValues
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormSymmBilinEqSumLiftsOdd
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl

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

theorem GlobalTheory.Poinc.symm_bilin_pow_dvd_of_lifts {Y : Type} [AddCommGroup Y] (n N : ℕ) (hodd : Odd N)
    (eb : Y ≃ₗ[ℤ] (Fin n → ℤ)) (μ : (Fin n → ZMod N) → Y)
    (hμ : ∀ cl i, ((eb (μ cl) i : ℤ) : ZMod N) = cl i)
    (B : LinearMap.BilinForm ℤ Y) (hB : ∀ x y, B x y = B y x) (h0 : ∀ cl, B (μ cl) (μ cl) = 0) :
    ∀ k : ℕ, ∀ x y, (N : ℤ) ^ k ∣ B x y := by sorry
