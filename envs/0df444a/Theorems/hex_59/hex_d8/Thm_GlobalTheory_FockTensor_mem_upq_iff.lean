-- Prove2me | Theorems.hex_59.hex_d8.Thm_GlobalTheory_FockTensor_mem_upq_iff
-- name    : GlobalTheory.FockTensor.mem_upq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:17:24.688236+00:00
-- url     : https://prove2.me/theorems/59d8e074-855c-59ae-bdc1-53d87f956105
-- title:
--   Fock Tensor: mem upq iff
-- statement:
--   The Fock Tensor construction uses the mem upq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L62-L75

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Matrix

theorem GlobalTheory.FockTensor.mem_upq_iff {p q : ℕ} (Z : Mat p q) : Z ∈ upq p q ↔ adjZ Z = -Z := by sorry
