-- Prove2me | Theorems.hex_b6.hex_47.Thm_UpperTheory_V_Loc_Thick_rTensor_act
-- name    : UpperTheory.V.Loc.Thick.rTensor_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:42.9635+00:00
-- url     : https://prove2.me/theorems/b6477795-5ab3-4730-ae78-f270d4409924
-- title:
--   Thick: r Tensor act
-- statement:
--   The Thick construction uses the r Tensor act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L335-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L335-L341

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
variable {A V : Type} [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V] [IsScalarTower Q A V]
  {F P : Type} [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
variable {A' V' : Type} [CommRing A'] [Algebra Q A'] [AddCommGroup V'] [Module A' V'] [Module Q V']
  [IsScalarTower Q A' V']
omit [Algebra Q P]

theorem UpperTheory.V.Loc.Thick.rTensor_act [Module Q P] (p : V →ₗ[Q] V') (g : V →ₗ[A] V) (g' : V' →ₗ[A'] V')
    (hp : ∀ v, p (g v) = g' (p v)) (u : P →ₗ[Q] P) (y : V ⊗[Q] P) :
    p.rTensor P (AlgebraTensorModule.map g u y) = AlgebraTensorModule.map g' u (p.rTensor P y) := by sorry
