-- Prove2me | Theorems.hex_af.hex_42.Thm_UpperTheory_V_Loc_Thick_lift_param
-- name    : UpperTheory.V.Loc.Thick.lift_param
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:29.827508+00:00
-- url     : https://prove2.me/theorems/af42148f-754e-528f-92e1-1988f30f66c0
-- title:
--   Thick: lift param
-- statement:
--   The Thick construction uses the lift param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L123-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L123-L176

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
omit [Algebra Q E] [Algebra Q B] [IsScalarTower Q E B]

theorem UpperTheory.V.Loc.Thick.lift_param [Module.Finite E B] (hπ : ∀ a, π a = 0 → IsNilpotent a)
    {C C' : Type} [AddCommGroup C] [Module B C] [Module Q C] [AddCommGroup C'] [Module E C'] [Module Q C']
    {q : C →ₗ[Q] C'} {Γ : (B →ₗ[E] E) → C →ₗ[Q] C'} (hX : Red π p Λ) (hC : Red π q Γ)
    (φ : C →ₗ[B] X) (φ' : C' →ₗ[E] X') (hφ : ∀ c, p (φ c) = φ' (q c))
    (S T : Submodule B X) (S' T' : Submodule E X') (hTS : T ≤ S) (hφS : ∀ c, φ c ∈ S)
    (hT : ∀ y ∈ T', ∃ x ∈ T, p x = y)
    (hΛ : ∀ (f : B →ₗ[E] E) (J : Ideal B), (∀ j ∈ J, ∀ a, f (a * j) = π a * f j) →
      ∀ y ∈ (J • ⊤ : Submodule B X), (y ∈ S → Λ f y ∈ S') ∧ (y ∈ T → Λ f y ∈ T'))
    (h : ∀ y ∈ S', ∃! c, y - φ' c ∈ T') : ∀ y ∈ S, ∃! c, y - φ c ∈ T := by sorry
