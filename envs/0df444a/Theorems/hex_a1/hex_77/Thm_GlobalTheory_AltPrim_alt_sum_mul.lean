-- Prove2me | Theorems.hex_a1.hex_77.Thm_GlobalTheory_AltPrim_alt_sum_mul
-- name    : GlobalTheory.AltPrim.alt_sum_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:53.355397+00:00
-- url     : https://prove2.me/theorems/a1771bea-41eb-5d59-be59-138eb8da0bc6
-- title:
--   Alt Prim: alt sum mul
-- statement:
--   The Alt Prim construction uses the alt sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L131-L145

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartialsStatement
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExistsStatement
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifference
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AltPrim

theorem GlobalTheory.AltPrim.alt_sum_mul (n : ℕ) (ψ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (hψ : ∀ (σ : Equiv.Perm (Fin (n + 1))) (P : MvPolynomial (Fin (n + 1)) ℝ),
      ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P)
    (τ : Equiv.Perm (Fin (n + 1))) :
    ψ (X (τ 0) * ∏ j : Fin (n + 1), (-X (τ j)) ^ (n - (j : ℕ))) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * ψ ((∑ j : Fin (n + 1), X j) * ∏ j : Fin (n + 1), (-X j) ^ (n - (j : ℕ))) := by sorry
