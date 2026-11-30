-- Prove2me | Theorems.hex_a7.hex_e0.Thm_KStar_Choice_RamLE_pred_le
-- name    : KStar.Choice.RamLE.pred_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:57.139887+00:00
-- url     : https://prove2.me/theorems/a7e0e4a7-02a6-5102-bcc4-23048428cb8b
-- title:
--   Ram LE: pred le
-- statement:
--   The Ram LE construction uses the pred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean#L104-L110

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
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
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}

theorem KStar.Choice.RamLE.pred_le {E : Type*} [Field E] [NumberField E] {l e : ℕ} (hl : l.Prime)
    (h : RamLE E l e) : l - 1 ≤ e * rootDeg E l := by sorry
