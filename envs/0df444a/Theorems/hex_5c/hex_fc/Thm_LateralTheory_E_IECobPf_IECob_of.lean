-- Prove2me | Theorems.hex_5c.hex_fc.Thm_LateralTheory_E_IECobPf_IECob_of
-- name    : LateralTheory.E.IECobPf.IECob_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:48:38.079242+00:00
-- url     : https://prove2.me/theorems/5cfcd072-af4f-5b6d-96c4-44ab6254a710
-- title:
--   IECob Pf: IECob of
-- statement:
--   The IECob Pf construction uses the IECob of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECobPf.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECobPf.lean#L10-L15

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_42.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_IECobPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.IECobPf

theorem LateralTheory.E.IECobPf.IECob_of : LateralTheory.E.ULAStalkPf.IECob := by sorry
