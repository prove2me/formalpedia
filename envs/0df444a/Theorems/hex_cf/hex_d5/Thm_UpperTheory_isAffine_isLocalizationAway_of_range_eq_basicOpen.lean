-- Prove2me | Theorems.hex_cf.hex_d5.Thm_UpperTheory_isAffine_isLocalizationAway_of_range_eq_basicOpen
-- name    : UpperTheory.isAffine_isLocalizationAway_of_range_eq_basicOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:41.808263+00:00
-- url     : https://prove2.me/theorems/cfd5af75-5eb9-4493-a42a-f54a60c89105
-- title:
--   Upper Theory: is Affine is Localization Away of range eq basic Open
-- statement:
--   The Upper Theory construction uses the is Affine is Localization Away of range eq basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsAffineIsLocalizationAwayOfRangeEqBasicOpen.lean#L5-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsAffineIsLocalizationAwayOfRangeEqBasicOpen.lean#L5-L49

import Mathlib
import Definitions.hex_83.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsAffineIsLocalizationAwayOfRangeEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry

theorem UpperTheory.isAffine_isLocalizationAway_of_range_eq_basicOpen :
    ∀ {U W : Scheme.{0}} [IsAffine U] (a : W ⟶ U) [IsOpenImmersion a] (t : Γ(U, ⊤)),
        Set.range a = (U.basicOpen t : Set U) →
        IsAffine W ∧ (∀ x : Γ(W, ⊤), ∃ (k : ℕ) (y : Γ(U, ⊤)), a.appTop.hom t ^ k * x = a.appTop.hom y) ∧
          ∀ y : Γ(U, ⊤), a.appTop.hom y = 0 → ∃ k : ℕ, t ^ k * y = 0 := by sorry
