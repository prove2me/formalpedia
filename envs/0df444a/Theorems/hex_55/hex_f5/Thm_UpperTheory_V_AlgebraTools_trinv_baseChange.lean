-- Prove2me | Theorems.hex_55.hex_f5.Thm_UpperTheory_V_AlgebraTools_trinv_baseChange
-- name    : UpperTheory.V.AlgebraTools.trinv_baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:42.355024+00:00
-- url     : https://prove2.me/theorems/55f5773a-57fd-5ef6-adb4-7b33145bf3a6
-- title:
--   Algebra Tools: trinv base Change
-- statement:
--   The Algebra Tools construction uses the trinv base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TrinvBaseChange.lean#L6-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TrinvBaseChange.lean#L6-L46

import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InvAlg
import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_29.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TrinvBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.trinv_baseChange :
    ∀ {B E : Type} [CommRing B] [Ring E] [Algebra B E] (T : TrInv B E) (B' : Type) [CommRing B'] [Algebra B B'], ∃ T' : TrInv B' (B' ⊗[B] E), (∀ y, T'.st (1 ⊗ₜ y) = 1 ⊗ₜ T.st y) ∧ ∀ y, T'.tr (1 ⊗ₜ y) = algebraMap B B' (T.tr y) := by sorry
