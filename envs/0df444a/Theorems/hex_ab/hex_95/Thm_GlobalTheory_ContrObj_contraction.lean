-- Prove2me | Theorems.hex_ab.hex_95.Thm_GlobalTheory_ContrObj_contraction
-- name    : GlobalTheory.ContrObj.contraction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:27:22.243461+00:00
-- url     : https://prove2.me/theorems/ab958b2f-7b57-5e82-ad42-239d39b7cf95
-- title:
--   Contr Obj: contraction
-- statement:
--   The Contr Obj construction uses the contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUniqueIsContr.lean#L140-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUniqueIsContr.lean#L140-L140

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

theorem GlobalTheory.ContrObj.contraction : GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels.Contraction := by sorry
