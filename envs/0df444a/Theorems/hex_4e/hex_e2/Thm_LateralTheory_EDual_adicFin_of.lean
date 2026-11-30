-- Prove2me | Theorems.hex_4e.hex_e2.Thm_LateralTheory_EDual_adicFin_of
-- name    : LateralTheory.EDual.adicFin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:44.516247+00:00
-- url     : https://prove2.me/theorems/4ee291f8-1b13-5eba-9fa0-8eb14dd8ae79
-- title:
--   EDual: adic Fin of
-- statement:
--   The EDual construction uses the adic Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleDuality/AdicFinCut.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleDuality/AdicFinCut.lean#L14-L22

import Definitions.hex_c7.hex_48.Def_Development_EtaleCohomology_EtaleDuality_PointClasses
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_4b.hex_80.Def_Development_EtaleCohomology_EtaleDuality_AdicFinCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.EDual

theorem LateralTheory.EDual.adicFin_of (h1 : LateralTheory.KummerTheory.Bock) (h2 : LateralTheory.KummerTheory.AdicLim) : AdicFin := by sorry
