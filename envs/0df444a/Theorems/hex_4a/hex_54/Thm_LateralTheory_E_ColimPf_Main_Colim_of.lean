-- Prove2me | Theorems.hex_4a.hex_54.Thm_LateralTheory_E_ColimPf_Main_Colim_of
-- name    : LateralTheory.E.ColimPf.Main.Colim_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:07.90671+00:00
-- url     : https://prove2.me/theorems/4a54893b-15c3-53d6-aa65-2b716f6ad356
-- title:
--   Main: Colim of
-- statement:
--   The Main construction uses the Colim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselColimits/ColimOf.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselColimits/ColimOf.lean#L5-L6

import Definitions.hex_6b.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_EtaleLiftToStrictLocalRingUniqueOnResidueField
import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
import Theorems.hex_84.hex_10.Thm_LateralTheory_E_ColimPf_Colim_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.ColimPf LateralTheory.E.ColimPf.Main

theorem LateralTheory.E.ColimPf.Main.Colim_of (hA : LateralTheory.E.ColimPf.Absorb) (hD : LateralTheory.E.ColimPf.Descend) : LateralTheory.E.SHLocPf.Colim := by sorry
