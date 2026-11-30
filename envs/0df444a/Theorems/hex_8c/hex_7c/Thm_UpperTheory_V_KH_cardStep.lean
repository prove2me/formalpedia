-- Prove2me | Theorems.hex_8c.hex_7c.Thm_UpperTheory_V_KH_cardStep
-- name    : UpperTheory.V.KH.cardStep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:20:05.496519+00:00
-- url     : https://prove2.me/theorems/8c7c606b-99b5-441f-b097-12c059fab53a
-- title:
--   KH: card Step
-- statement:
--   The KH construction uses the card Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/CardStep.lean#L5-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/CardStep.lean#L5-L28

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_20.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_CardStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.cardStep :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
      (a c : ℕ), Function.Exact f g → CardLe A a → CardLe C c → CardLe B (a * c) := by sorry
