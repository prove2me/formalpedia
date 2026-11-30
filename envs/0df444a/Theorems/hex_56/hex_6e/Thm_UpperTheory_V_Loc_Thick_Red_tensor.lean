-- Prove2me | Theorems.hex_56.hex_6e.Thm_UpperTheory_V_Loc_Thick_Red_tensor
-- name    : UpperTheory.V.Loc.Thick.Red.tensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:24.342259+00:00
-- url     : https://prove2.me/theorems/566e5aa1-8137-5c04-91f6-687dd6b0f324
-- title:
--   Red: tensor
-- statement:
--   The Red construction uses the tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L198-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L198-L223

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
variable [IsScalarTower Q B X] [IsScalarTower Q E X']
omit [IsScalarTower Q E B]

theorem UpperTheory.V.Loc.Thick.Red.tensor (h : Red π p Λ) (P : Type) [AddCommGroup P] [Module Q P] :
    Red π (p.rTensor P) fun f => (Λ f).rTensor P := by sorry
