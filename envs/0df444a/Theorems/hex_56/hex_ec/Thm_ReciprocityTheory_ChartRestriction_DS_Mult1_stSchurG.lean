-- Prove2me | Theorems.hex_56.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stSchurG
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.stSchurG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:02.974558+00:00
-- url     : https://prove2.me/theorems/56ec473c-bda9-5fe1-8cba-b392c0a0cbfe
-- title:
--   Mult1: st Schur G
-- statement:
--   The Mult1 construction uses the st Schur G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurG.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurG.lean#L6-L17

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Definitions.hex_46.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.stSchurG : StSchurG := by sorry
