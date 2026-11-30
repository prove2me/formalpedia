-- Prove2me | Theorems.hex_77.hex_9d.Thm_GlobalTheory_CompanionTheory_AdaptedFrame_revMatrix_mul_apply
-- name    : GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_mul_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:25.642709+00:00
-- url     : https://prove2.me/theorems/779df8ee-e171-5def-a795-c67ea0063ef9
-- title:
--   Adapted Frame: rev Matrix mul apply
-- statement:
--   The Adapted Frame construction uses the rev Matrix mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L16-L22

import Mathlib
import Definitions.hex_72.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdaptedFrame
variable {Φ : Type} [Field Φ] {r : ℕ}

theorem GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_mul_apply (A : Matrix (Fin r) (Fin r) Φ) (a b : Fin r) :
    (revMatrix Φ r * A) a b = A (Fin.rev a) b := by sorry
