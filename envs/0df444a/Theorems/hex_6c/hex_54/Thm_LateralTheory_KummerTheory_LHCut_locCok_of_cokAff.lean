-- Prove2me | Theorems.hex_6c.hex_54.Thm_LateralTheory_KummerTheory_LHCut_locCok_of_cokAff
-- name    : LateralTheory.KummerTheory.LHCut.locCok_of_cokAff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:58.776212+00:00
-- url     : https://prove2.me/theorems/6c543f9f-2279-5209-bb32-10282030c0ff
-- title:
--   LHCut: loc Cok of cok Aff
-- statement:
--   The LHCut construction uses the loc Cok of cok Aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean#L50-L50

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.locCok_of_cokAff (hC : CokAff) : LocCok := by sorry
