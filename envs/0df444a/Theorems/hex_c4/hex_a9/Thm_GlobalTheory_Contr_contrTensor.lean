-- Prove2me | Theorems.hex_c4.hex_a9.Thm_GlobalTheory_Contr_contrTensor
-- name    : GlobalTheory.Contr.contrTensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:53:34.096428+00:00
-- url     : https://prove2.me/theorems/c4a90afa-dfbc-5c32-a1cc-e054b66377b9
-- title:
--   Contr: contr Tensor
-- statement:
--   The Contr construction uses the contr Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean#L72-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean#L72-L119

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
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
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels

theorem GlobalTheory.Contr.contrTensor : ContrTensor := by sorry
