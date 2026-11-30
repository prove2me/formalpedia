-- Prove2me | Theorems.hex_95.hex_16.Thm_LateralTheory_E_MVPf_StdPB_of
-- name    : LateralTheory.E.MVPf.StdPB_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:16.496442+00:00
-- url     : https://prove2.me/theorems/951651b7-ed17-5716-9e38-f175c7406b62
-- title:
--   MVPf: Std PB of
-- statement:
--   The MVPf construction uses the Std PB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdPBPf.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdPBPf.lean#L85-L88

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_c4.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_StdPBPf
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
open LateralTheory.E.StandardPushout

theorem LateralTheory.E.MVPf.StdPB_of : LateralTheory.E.MVPf.StdPB := by sorry
