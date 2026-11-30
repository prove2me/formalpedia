-- Prove2me | Theorems.hex_d0.hex_0d.Thm_GlobalTheory_FockTensor_adjZ_adjZ
-- name    : GlobalTheory.FockTensor.adjZ_adjZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:10.459983+00:00
-- url     : https://prove2.me/theorems/d00d5bfa-069c-4f10-964b-12591aac0f21
-- title:
--   Fock Tensor: adj Z adj Z
-- statement:
--   The Fock Tensor construction uses the adj Z adj Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L28-L33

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

theorem GlobalTheory.FockTensor.adjZ_adjZ {p q : ℕ} (Z : Mat p q) : adjZ (adjZ Z) = Z := by sorry
