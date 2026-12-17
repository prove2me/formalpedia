-- Prove2me | Theorems.hex_61.hex_ca.Thm_EnsembleSpaces_composition_unique_up_to_iso
-- name    : EnsembleSpaces.composition_unique_up_to_iso
-- status  : Open
-- author  : @LG
-- created : 2026-12-17T18:01:57.826839+00:00
-- url     : https://prove2.me/theorems/61cabd2c-f5cc-5780-9576-f448f5f8169d
-- title:
--   Step — the universal product is unique up to affine isomorphism
-- statement:
--   Any two universal (tensor) products of the same convex spaces are affinely isomorphic, compatibly with the biaffine inclusions. A structural consequence of the universal property (the product is essentially unique).
-- source:
--   https://assumptionsofphysics.org/problems/020-ComposableSpace

import Mathlib
import Definitions.hex_2c.hex_c6.Def_EnsembleSpaces_Defs

namespace EnsembleSpaces
theorem composition_unique_up_to_iso (A B : ConvexSpace)
    (T₁ : ConvexSpace) (t₁ : A.carrier × B.carrier → T₁.carrier)
    (h₁ : IsBiaffine A B T₁ t₁ ∧ ∀ (C : ConvexSpace) (f : A.carrier × B.carrier → C.carrier), IsBiaffine A B C f → ∃! f' : T₁.carrier → C.carrier, IsAffine T₁ C f' ∧ ∀ x, f x = f' (t₁ x))
    (T₂ : ConvexSpace) (t₂ : A.carrier × B.carrier → T₂.carrier)
    (h₂ : IsBiaffine A B T₂ t₂ ∧ ∀ (C : ConvexSpace) (f : A.carrier × B.carrier → C.carrier), IsBiaffine A B C f → ∃! f' : T₂.carrier → C.carrier, IsAffine T₂ C f' ∧ ∀ x, f x = f' (t₂ x)) :
    ∃ e : T₁.carrier → T₂.carrier, IsAffine T₁ T₂ e ∧ Function.Bijective e ∧ ∀ x, e (t₁ x) = t₂ x := by sorry
end EnsembleSpaces
