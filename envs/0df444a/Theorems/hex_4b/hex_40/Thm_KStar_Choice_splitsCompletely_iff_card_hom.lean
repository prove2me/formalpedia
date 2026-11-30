-- Prove2me | Theorems.hex_4b.hex_40.Thm_KStar_Choice_splitsCompletely_iff_card_hom
-- name    : KStar.Choice.splitsCompletely_iff_card_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:03.222295+00:00
-- url     : https://prove2.me/theorems/4b4044bf-3efe-4c8a-9d4b-ab89989209af
-- title:
--   Choice: splits Completely iff card hom
-- statement:
--   The Choice construction uses the splits Completely iff card hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/SplitDef.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/SplitDef.lean#L94-L107

import Mathlib
import Definitions.hex_1a.hex_95.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_SplitDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open KStar KStar.Choice

theorem KStar.Choice.splitsCompletely_iff_card_hom (E : Type*) [Field E] [NumberField E] {p : ℕ}
    (hp : p.Prime) :
    SplitsCompletely E p ↔ Nat.card (𝓞 E →+* ZMod p) = Module.finrank ℚ E := by sorry
