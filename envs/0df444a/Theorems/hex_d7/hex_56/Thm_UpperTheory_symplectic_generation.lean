-- Prove2me | Theorems.hex_d7.hex_56.Thm_UpperTheory_symplectic_generation
-- name    : UpperTheory.symplectic_generation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:47.376509+00:00
-- url     : https://prove2.me/theorems/d7563498-bb56-4672-aea4-7245064f3887
-- title:
--   Upper Theory: symplectic generation
-- statement:
--   The Upper Theory construction uses the symplectic generation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SymmetricShiftIsUnit.lean#L54-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SymmetricShiftIsUnit.lean#L54-L144

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricShiftIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix

theorem UpperTheory.symplectic_generation :
    ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] [DecidableEq κ]
        (P : ((κ → K) × (κ → K) → (κ → K) × (κ → K)) → Prop),
        (∀ f g, P f → P g → P (f ∘ g)) →
        P (fun w => (w.2, -w.1)) →
        (∀ S : Matrix κ κ K, S.IsSymm → P (fun w => (w.1, w.2 + S.mulVec w.1))) →
        (∀ A A' : Matrix κ κ K, A' * A = 1 → P (fun w => (A.mulVec w.1, A'.transpose.mulVec w.2))) →
        ∀ g : (κ → K) × (κ → K) →ₗ[K] (κ → K) × (κ → K),
          (∀ w w', dotProduct (g w).1 (g w').2 - dotProduct (g w').1 (g w).2 = dotProduct w.1 w'.2 - dotProduct w'.1 w.2) →
          P g := by sorry
