-- Prove2me | Theorems.hex_49.hex_d4.Thm_Cmp6_cPd_eq_cP
-- name    : Cmp6.cPd_eq_cP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:42:30.451659+00:00
-- url     : https://prove2.me/theorems/49d46ed9-fa58-5ce4-9f05-5c749b0963a1
-- title:
--   Cmp6: c Pd eq c P
-- statement:
--   The Cmp6 construction uses the c Pd eq c P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/Assembly.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/Assembly.lean#L18-L18

import Mathlib
import Definitions.hex_be.hex_a8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisPlusHomAlgebraMap
import Definitions.hex_a7.hex_7b.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcFrob
import Definitions.hex_fd.hex_b6.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfInverseMaps_AinfInvMapGOC
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_62.hex_9a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
import Definitions.hex_3d.hex_c9.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisLogTeichmullerEqT
import Definitions.hex_67.hex_c3.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_CAFrobAinf
import Definitions.hex_e6.hex_f4.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge Formalism.BasicNotions.Loc
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.cPd_eq_cP : cPd l = cP l := by sorry
