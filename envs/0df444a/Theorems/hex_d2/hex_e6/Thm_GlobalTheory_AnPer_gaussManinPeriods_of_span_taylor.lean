-- Prove2me | Theorems.hex_d2.hex_e6.Thm_GlobalTheory_AnPer_gaussManinPeriods_of_span_taylor
-- name    : GlobalTheory.AnPer.gaussManinPeriods_of_span_taylor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:29:32.274999+00:00
-- url     : https://prove2.me/theorems/d2e649c5-5946-53ac-b52a-b1d97c1edc86
-- title:
--   An Per: gauss Manin Periods of span taylor
-- statement:
--   The An Per construction uses the gauss Manin Periods of span taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussManinPeriodsOfSpanAndTaylorClauses.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussManinPeriodsOfSpanAndTaylorClauses.lean#L15-L17

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_f9.hex_81.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FamUnif
import Definitions.hex_e3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsOfParts
import Definitions.hex_c9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamUnifHolds
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsExistAffineZeroSectionStatement
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrationOverCyclesHomStatement
import Definitions.hex_3a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PchernOfStatement
import Definitions.hex_9d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodHomPushEndStatement
import Definitions.hex_7a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePeriodEqFamilyPeriodValueStatement
import Definitions.hex_ff.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLatticeStatement
import Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsOfSpanAndTaylorClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AnPer

theorem GlobalTheory.AnPer.gaussManinPeriods_of_span_taylor : PSpan → PTaylor → GlobalTheory.Published.GaussManinPeriods := by sorry
