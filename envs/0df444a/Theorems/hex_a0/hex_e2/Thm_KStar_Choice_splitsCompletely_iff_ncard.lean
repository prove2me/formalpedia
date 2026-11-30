-- Prove2me | Theorems.hex_a0.hex_e2.Thm_KStar_Choice_splitsCompletely_iff_ncard
-- name    : KStar.Choice.splitsCompletely_iff_ncard
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:56.837367+00:00
-- url     : https://prove2.me/theorems/a0e2b078-a90a-45ab-bf92-d690e120daa2
-- title:
--   Choice: splits Completely iff ncard
-- statement:
--   The Choice construction uses the splits Completely iff ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/SplitDef.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/SplitDef.lean#L81-L92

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

theorem KStar.Choice.splitsCompletely_iff_ncard (E : Type*) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) :
    SplitsCompletely E p ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by sorry
