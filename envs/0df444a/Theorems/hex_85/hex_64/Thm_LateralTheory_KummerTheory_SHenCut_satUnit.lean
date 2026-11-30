-- Prove2me | Theorems.hex_85.hex_64.Thm_LateralTheory_KummerTheory_SHenCut_satUnit
-- name    : LateralTheory.KummerTheory.SHenCut.satUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:10.292509+00:00
-- url     : https://prove2.me/theorems/8564900c-4aaa-57b7-bd0b-163247e75153
-- title:
--   SHen Cut: sat Unit
-- statement:
--   The SHen Cut construction uses the sat Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCutPf.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCutPf.lean#L8-L25

import Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut
import Definitions.hex_26.hex_ce.Def_Development_EtaleCohomology_KummerTheory_SHenCutPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SHenCut

theorem LateralTheory.KummerTheory.SHenCut.satUnit : SatUnit := by sorry
