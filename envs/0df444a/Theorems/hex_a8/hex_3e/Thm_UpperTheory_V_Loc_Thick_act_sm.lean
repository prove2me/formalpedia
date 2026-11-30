-- Prove2me | Theorems.hex_a8.hex_3e.Thm_UpperTheory_V_Loc_Thick_act_sm
-- name    : UpperTheory.V.Loc.Thick.act_sm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:46.283904+00:00
-- url     : https://prove2.me/theorems/a83e8166-dd43-4204-af6d-5bc3ded7bbdc
-- title:
--   Thick: act sm
-- statement:
--   The Thick construction uses the act sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L289-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L289-L299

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

theorem UpperTheory.V.Loc.Thick.act_sm (g : V →ₗ[A] V) (u : P →ₗ[Q] P) (hu : ∀ (k : F) b, u (k • b) = k • u b) (c : A ⊗[Q] F)
    (y : V ⊗[Q] P) :
    AlgebraTensorModule.map g u (sm V P c y) = sm V P c (AlgebraTensorModule.map g u y) := by sorry
