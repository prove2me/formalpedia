-- Prove2me | Theorems.hex_76.hex_3e.Thm_UpperTheory_mono_flat_of_affine_appLE_flat_epi
-- name    : UpperTheory.mono_flat_of_affine_appLE_flat_epi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:10.819511+00:00
-- url     : https://prove2.me/theorems/763eb2fe-e982-4588-9271-f11b25826f98
-- title:
--   Upper Theory: mono flat of affine app LE flat epi
-- statement:
--   The Upper Theory construction uses the mono flat of affine app LE flat epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MonoFlatOfAffineAppLEFlatEpi.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MonoFlatOfAffineAppLEFlatEpi.lean#L21-L55

import Mathlib
import Definitions.hex_1b.hex_d9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoFlatOfAffineAppLEFlatEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

theorem UpperTheory.mono_flat_of_affine_appLE_flat_epi :
    ∀ {N Y P : Scheme.{0}} (f : Y ⟶ P) [IsAffineHom f] (f' : N ⟶ P) [IsAffineHom f']
        (m : N ⟶ Y), m ≫ f = f' →
        (∀ (U : P.Opens), IsAffineOpen U → ∀ hle : f' ⁻¹ᵁ U ≤ m ⁻¹ᵁ (f ⁻¹ᵁ U),
          (m.appLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ U) hle).hom.Flat ∧ Epi (m.appLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ U) hle)) →
        Mono m ∧ Flat m := by sorry
