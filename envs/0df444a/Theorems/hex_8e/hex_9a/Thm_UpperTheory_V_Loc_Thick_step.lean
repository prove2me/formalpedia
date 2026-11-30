-- Prove2me | Theorems.hex_8e.hex_9a.Thm_UpperTheory_V_Loc_Thick_step
-- name    : UpperTheory.V.Loc.Thick.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:34.539492+00:00
-- url     : https://prove2.me/theorems/8e9a97ae-a372-454e-95d4-66b34f7c0886
-- title:
--   Thick: step
-- statement:
--   The Thick construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L48-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L48-L79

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

theorem UpperTheory.V.Loc.Thick.step [Module.Finite E B] (hπ : ∀ a, π a = 0 → IsNilpotent a) (J : Ideal B) (hJ : J ≠ ⊥) :
    ∃ (J' : Ideal B) (t : B) (f : B →ₗ[E] E), J' < J ∧ t ∈ J ∧ f t = 1 ∧ (∀ j ∈ J, ∀ a, f (a * j) = π a * f j) ∧
      ∀ j ∈ J, f j = 0 → j ∈ J' := by sorry
