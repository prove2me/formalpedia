-- Prove2me | Theorems.hex_a6.hex_c4.Thm_GlobalTheory_RegSSObj_regularSemisimple
-- name    : GlobalTheory.RegSSObj.regularSemisimple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:09.311758+00:00
-- url     : https://prove2.me/theorems/a6c4c4cc-d0a5-57b2-a8ae-72ff5ac75e10
-- title:
--   Reg SSObj: regular Semisimple
-- statement:
--   The Reg SSObj construction uses the regular Semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleUnitaryGroupConcrete.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleUnitaryGroupConcrete.lean#L7-L8

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_e0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleOf
import Definitions.hex_52.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleUnitaryGroupConcrete
import Theorems.hex_17.hex_75.Thm_GlobalTheory_RegSS_regularSemisimple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegSSObj

theorem GlobalTheory.RegSSObj.regularSemisimple : GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple := by sorry
