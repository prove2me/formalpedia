-- Prove2me | Theorems.hex_a8.hex_bb.Thm_GlobalTheory_AdeleCocompact_properSpace_completion
-- name    : GlobalTheory.AdeleCocompact.properSpace_completion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:25:04.113065+00:00
-- url     : https://prove2.me/theorems/a8bb1a37-6ef8-5279-b8ea-252d5bb9ef64
-- title:
--   Adele Cocompact: proper Space completion
-- statement:
--   The Adele Cocompact construction uses the proper Space completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCompactAdeleRingModNumberField.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCompactAdeleRingModNumberField.lean#L34-L38

import Mathlib
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.AdeleCocompact
variable (F : Type) [Field F] [NumberField F]
omit [NumberField F]

theorem GlobalTheory.AdeleCocompact.properSpace_completion (v : InfinitePlace F) : ProperSpace v.Completion := by sorry
