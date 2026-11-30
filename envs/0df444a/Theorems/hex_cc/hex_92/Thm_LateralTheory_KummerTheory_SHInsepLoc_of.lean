-- Prove2me | Theorems.hex_cc.hex_92.Thm_LateralTheory_KummerTheory_SHInsepLoc_of
-- name    : LateralTheory.KummerTheory.SHInsepLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:38.327131+00:00
-- url     : https://prove2.me/theorems/cc9205a4-45b2-5efb-afb1-4aca3092033d
-- title:
--   Kummer Theory: SHInsep Loc of
-- statement:
--   The Kummer Theory construction uses the SHInsep Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepLocPf.lean#L36-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepLocPf.lean#L36-L73

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_65.hex_e7.Def_Development_EtaleCohomology_KummerTheory_SHInsepLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.SHInsepLoc_of : SHInsepLoc := by sorry
