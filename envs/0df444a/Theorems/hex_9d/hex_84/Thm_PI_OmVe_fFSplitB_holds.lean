-- Prove2me | Theorems.hex_9d.hex_84.Thm_PI_OmVe_fFSplitB_holds
-- name    : PI.OmVe.fFSplitB_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:21.179208+00:00
-- url     : https://prove2.me/theorems/9d84d2b3-16b6-5f33-a5f1-97ec23a2a9fd
-- title:
--   Om Ve: f FSplit B holds
-- statement:
--   The Om Ve construction uses the f FSplit B holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FFSplitBHolds.lean#L10-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FFSplitBHolds.lean#L10-L89

import Mathlib
import Definitions.hex_16.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_DcountSplit
import Definitions.hex_ad.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFSplitBHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVe
open PI.VolStabSW Matrix

theorem PI.OmVe.fFSplitB_holds : PI.OmVd.FFSplitB := by sorry
