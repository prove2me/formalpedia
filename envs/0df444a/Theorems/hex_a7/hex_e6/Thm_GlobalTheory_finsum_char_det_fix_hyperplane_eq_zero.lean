-- Prove2me | Theorems.hex_a7.hex_e6.Thm_GlobalTheory_finsum_char_det_fix_hyperplane_eq_zero
-- name    : GlobalTheory.finsum_char_det_fix_hyperplane_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:29:22.023812+00:00
-- url     : https://prove2.me/theorems/a7e63e53-5d3a-45ef-b597-872b0fcaa80a
-- title:
--   Global Theory: finsum char det fix hyperplane eq zero
-- statement:
--   The Global Theory construction uses the finsum char det fix hyperplane eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsumCharDetFixHyperplaneEqZero.lean#L10-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsumCharDetFixHyperplaneEqZero.lean#L10-L78

import Mathlib
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory
open Matrix

theorem GlobalTheory.finsum_char_det_fix_hyperplane_eq_zero :
    ∀ (k : Type) [Field k] [Finite k] (r : ℕ) (ξ : kˣ →* ℂˣ), ξ ≠ 1 → ∀ a : Fin r → k, a ≠ 0 →
      ∑ᶠ g ∈ {g : GL (Fin r) k | ∀ v, a ⬝ᵥ v = 0 → (g : Matrix (Fin r) (Fin r) k).mulVec v = v},
        ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) = 0 := by sorry
