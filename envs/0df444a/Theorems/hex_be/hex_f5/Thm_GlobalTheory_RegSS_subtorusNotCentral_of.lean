-- Prove2me | Theorems.hex_be.hex_f5.Thm_GlobalTheory_RegSS_subtorusNotCentral_of
-- name    : GlobalTheory.RegSS.subtorusNotCentral_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:03:51.68893+00:00
-- url     : https://prove2.me/theorems/bef51b5f-bfc4-56c3-bc79-1a455b0f8346
-- title:
--   Reg SS: subtorus Not Central of
-- statement:
--   The Reg SS construction uses the subtorus Not Central of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NontrivialSplitSubtorusNotCentral.lean#L10-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NontrivialSplitSubtorusNotCentral.lean#L10-L62

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_99.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NontrivialSplitSubtorusNotCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms GlobalTheory.RegSS
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS

theorem GlobalTheory.RegSS.subtorusNotCentral_of (hU : UnitaryCommutant) (hL : SubtorusLaurent)
    (hC : CharacterMonomial) : SubtorusNotCentral := by sorry
