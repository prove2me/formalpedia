-- Prove2me | Theorems.hex_c4.hex_65.Thm_GlobalTheory_T_referencePeriodIntegral_bundlePoints_of_overColumns
-- name    : GlobalTheory.T.referencePeriodIntegral_bundlePoints_of_overColumns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:04.970531+00:00
-- url     : https://prove2.me/theorems/c465d703-6e56-53f7-9071-efbb7acc3de0
-- title:
--   T: reference Period Integral bundle Points of over Columns
-- statement:
--   The T construction uses the reference Period Integral bundle Points of over Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReferencePeriodIntegralBundlePointsOfOverColumnsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReferencePeriodIntegralBundlePointsOfOverColumnsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumns
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.referencePeriodIntegral_bundlePoints_of_overColumns : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.PeriodAtZeroAtBundlePoints Q Lk := by sorry
