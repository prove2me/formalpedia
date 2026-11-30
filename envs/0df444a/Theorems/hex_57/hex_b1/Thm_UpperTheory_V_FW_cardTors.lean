-- Prove2me | Theorems.hex_57.hex_b1.Thm_UpperTheory_V_FW_cardTors
-- name    : UpperTheory.V.FW.cardTors
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:09.323802+00:00
-- url     : https://prove2.me/theorems/57b1952a-5e82-4d4f-9acd-f846000e8f57
-- title:
--   FW: card Tors
-- statement:
--   The FW construction uses the card Tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CardTors.lean#L22-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CardTors.lean#L22-L60

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_8a.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CardTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.FW

theorem UpperTheory.V.FW.cardTors :
    ∀ (C : Type) [CommGroup C] [Finite C], (∀ n : ℕ, (powR C n).index = Nat.card (torK C n)) ∧ ∀ (l : ℕ) [Fact l.Prime], Nat.card (C →* Multiplicative (ZMod l)) = (powR C l).index := by sorry
