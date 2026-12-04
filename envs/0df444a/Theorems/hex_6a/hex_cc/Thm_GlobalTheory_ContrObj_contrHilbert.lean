-- Prove2me | Theorems.hex_6a.hex_cc.Thm_GlobalTheory_ContrObj_contrHilbert
-- name    : GlobalTheory.ContrObj.contrHilbert
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:25.6709+00:00
-- url     : https://prove2.me/theorems/6acce2ac-910a-5b90-9fb5-2eab3bd0e82d
-- title:
--   Contr Obj: contr Hilbert
-- statement:
--   The Contr Obj construction uses the contr Hilbert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUniqueIsContr.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUniqueIsContr.lean#L57-L59

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_81.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIsContr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.ContrObj
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels

theorem GlobalTheory.ContrObj.contrHilbert : ContrHilbert := by sorry
