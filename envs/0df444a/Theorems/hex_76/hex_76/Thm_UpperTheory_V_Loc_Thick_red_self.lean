-- Prove2me | Theorems.hex_76.hex_76.Thm_UpperTheory_V_Loc_Thick_red_self
-- name    : UpperTheory.V.Loc.Thick.red_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:30.139173+00:00
-- url     : https://prove2.me/theorems/76766e33-8de9-4537-90e7-45525b06348d
-- title:
--   Thick: red self
-- statement:
--   The Thick construction uses the red self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L237-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L237-L245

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
variable (Q π)

theorem UpperTheory.V.Loc.Thick.red_self : Red π (π.toLinearMap.restrictScalars Q) fun f => f.restrictScalars Q := by sorry
