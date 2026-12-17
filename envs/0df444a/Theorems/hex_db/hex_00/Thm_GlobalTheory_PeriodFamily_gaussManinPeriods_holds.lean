-- Prove2me | Theorems.hex_db.hex_00.Thm_GlobalTheory_PeriodFamily_gaussManinPeriods_holds
-- name    : GlobalTheory.PeriodFamily.gaussManinPeriods_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:57:11.852322+00:00
-- url     : https://prove2.me/theorems/db0099e5-bbe2-5a27-bb93-e7968b7a8e52
-- title:
--   Period Family: gauss Manin Periods holds
-- statement:
--   The Period Family construction uses the gauss Manin Periods holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussManinPeriodsHolds.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussManinPeriodsHolds.lean#L12-L18

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsOfSpanAndTaylorClauses
import Definitions.hex_09.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSpanTopAndFinrankFromCechPeriods
import Definitions.hex_9c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod
import Definitions.hex_06.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PTaylor0
import Definitions.hex_76.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AnPer
open GlobalTheory GlobalTheory.PeriodFamily

theorem GlobalTheory.PeriodFamily.gaussManinPeriods_holds : GlobalTheory.Published.GaussManinPeriods := by sorry
