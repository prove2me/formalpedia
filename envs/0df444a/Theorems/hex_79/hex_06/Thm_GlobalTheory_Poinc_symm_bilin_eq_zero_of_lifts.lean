-- Prove2me | Theorems.hex_79.hex_06.Thm_GlobalTheory_Poinc_symm_bilin_eq_zero_of_lifts
-- name    : GlobalTheory.Poinc.symm_bilin_eq_zero_of_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:12.602328+00:00
-- url     : https://prove2.me/theorems/79066484-1113-5bf2-b9c2-5b27a74615cc
-- title:
--   Poinc: symm bilin eq zero of lifts
-- statement:
--   The Poinc construction uses the symm bilin eq zero of lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormSymmBilinEqSumLiftsOdd.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormSymmBilinEqSumLiftsOdd.lean#L59-L68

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

theorem GlobalTheory.Poinc.symm_bilin_eq_zero_of_lifts {Y : Type} [AddCommGroup Y] (n N : ℕ) (hN : 3 ≤ N) (hodd : Odd N)
    (eb : Y ≃ₗ[ℤ] (Fin n → ℤ)) (μ : (Fin n → ZMod N) → Y)
    (hμ : ∀ cl i, ((eb (μ cl) i : ℤ) : ZMod N) = cl i)
    (B : LinearMap.BilinForm ℤ Y) (hB : ∀ x y, B x y = B y x) (h0 : ∀ cl, B (μ cl) (μ cl) = 0) :
    B = 0 := by sorry
