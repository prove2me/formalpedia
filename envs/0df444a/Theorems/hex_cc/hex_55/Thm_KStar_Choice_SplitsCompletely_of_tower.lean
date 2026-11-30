-- Prove2me | Theorems.hex_cc.hex_55.Thm_KStar_Choice_SplitsCompletely_of_tower
-- name    : KStar.Choice.SplitsCompletely.of_tower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:07.57184+00:00
-- url     : https://prove2.me/theorems/cc557ea1-2b2a-5d8b-868c-02fcfb209393
-- title:
--   Splits Completely: of tower
-- statement:
--   The Splits Completely construction uses the of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/SplitDef.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/SplitDef.lean#L109-L118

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

theorem KStar.Choice.SplitsCompletely.of_tower {E L : Type*} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] {p : ℕ} (hp : p.Prime) (h : SplitsCompletely L p) :
    SplitsCompletely E p := by sorry
