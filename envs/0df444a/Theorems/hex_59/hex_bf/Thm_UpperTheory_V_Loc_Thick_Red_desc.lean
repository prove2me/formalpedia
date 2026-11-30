-- Prove2me | Theorems.hex_59.hex_bf.Thm_UpperTheory_V_Loc_Thick_Red_desc
-- name    : UpperTheory.V.Loc.Thick.Red.desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:16.619506+00:00
-- url     : https://prove2.me/theorems/59bf88aa-edba-5b5b-ac62-a8b14e9574b5
-- title:
--   Red: desc
-- statement:
--   The Red construction uses the desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L96-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L96-L119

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

theorem UpperTheory.V.Loc.Thick.Red.desc (h : Red π p Λ) {J J' : Ideal B} {t : B} {f : B →ₗ[E] E} (ht : t ∈ J)
    (hft : f t = 1) (hf : ∀ j ∈ J, ∀ a, f (a * j) = π a * f j) (hJ : ∀ j ∈ J, f j = 0 → j ∈ J')
    {y : X} (hy : y ∈ (J • ⊤ : Submodule B X)) {x : X} (hx : p x = Λ f y) :
    y - t • x ∈ (J' • ⊤ : Submodule B X) := by sorry
