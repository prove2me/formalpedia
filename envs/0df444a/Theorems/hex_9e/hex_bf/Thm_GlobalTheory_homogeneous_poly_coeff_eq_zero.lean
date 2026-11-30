-- Prove2me | Theorems.hex_9e.hex_bf.Thm_GlobalTheory_homogeneous_poly_coeff_eq_zero
-- name    : GlobalTheory.homogeneous_poly_coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:30:01.68639+00:00
-- url     : https://prove2.me/theorems/9ebfd96d-dc08-4c46-bf08-3460aefe3bb7
-- title:
--   Global Theory: homogeneous poly coeff eq zero
-- statement:
--   The Global Theory construction uses the homogeneous poly coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomogeneousPolyCoeffEqZero.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomogeneousPolyCoeffEqZero.lean#L8-L32

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_28.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory

theorem GlobalTheory.homogeneous_poly_coeff_eq_zero (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[l] M]
    (htf : ∀ (c : ℤ_[l]) (x : M), c ≠ 0 → c • x = 0 → x = 0) (w : ℕ) (c : Fin (w + 1) → M)
    (hv : ∀ u : Fin 2 → ℤ_[l], ∑ i : Fin (w + 1), (u 0 ^ (i : ℕ) * u 1 ^ (w - (i : ℕ))) • c i = 0) :
    c = 0 := by sorry
