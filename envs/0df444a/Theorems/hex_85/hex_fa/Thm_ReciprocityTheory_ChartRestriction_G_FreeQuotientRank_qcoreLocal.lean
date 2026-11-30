-- Prove2me | Theorems.hex_85.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_qcoreLocal
-- name    : ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.qcoreLocal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:24:12.111112+00:00
-- url     : https://prove2.me/theorems/85fa6fe7-b26c-40b4-ae23-7f0fbaa75c2a
-- title:
--   Free Quotient Rank: qcore Local
-- statement:
--   The Free Quotient Rank construction uses the qcore Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/QCoreLocalPf.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/QCoreLocalPf.lean#L10-L31

import Definitions.hex_9a.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreH
import Definitions.hex_33.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QuotShiftPf
import Definitions.hex_3c.hex_58.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FreeQuotPf
import Definitions.hex_a2.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_LocalLengthAverage
import Definitions.hex_53.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open NumberField IsDedekindDomain Module

theorem ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.qcoreLocal : QCoreLocalStatement := by sorry
