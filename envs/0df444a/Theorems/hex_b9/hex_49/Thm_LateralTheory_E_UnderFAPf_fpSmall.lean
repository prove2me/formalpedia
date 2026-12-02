-- Prove2me | Theorems.hex_b9.hex_49.Thm_LateralTheory_E_UnderFAPf_fpSmall
-- name    : LateralTheory.E.UnderFAPf.fpSmall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:33.779567+00:00
-- url     : https://prove2.me/theorems/b949664b-96cb-5b42-af0f-1936d6426c49
-- title:
--   Under FAPf: fp Small
-- statement:
--   The Under FAPf construction uses the fp Small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean#L13-L21

import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
import Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Cardinal
open LateralTheory LateralTheory.E LateralTheory.E.UnderFAPf

theorem LateralTheory.E.UnderFAPf.fpSmall (X : CommRingCat.{0}) : ObjectProperty.EssentiallySmall.{0} (FP X) := by sorry
