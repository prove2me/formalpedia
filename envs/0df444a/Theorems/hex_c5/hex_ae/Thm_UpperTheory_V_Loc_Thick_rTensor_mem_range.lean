-- Prove2me | Theorems.hex_c5.hex_ae.Thm_UpperTheory_V_Loc_Thick_rTensor_mem_range
-- name    : UpperTheory.V.Loc.Thick.rTensor_mem_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:52.60104+00:00
-- url     : https://prove2.me/theorems/c5aeb2bb-4a69-46bb-85bc-b1259cbf9620
-- title:
--   Thick: r Tensor mem range
-- statement:
--   The Thick construction uses the r Tensor mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L343-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L343-L351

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

theorem UpperTheory.V.Loc.Thick.rTensor_mem_range (p : V →ₗ[Q] V') (Φ : Submodule Q P) {y : V ⊗[Q] P}
    (hy : y ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[A] V) Φ.subtype)) :
    p.rTensor P y ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V' →ₗ[A'] V') Φ.subtype) := by sorry
