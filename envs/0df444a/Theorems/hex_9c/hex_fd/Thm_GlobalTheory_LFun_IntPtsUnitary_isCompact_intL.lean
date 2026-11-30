-- Prove2me | Theorems.hex_9c.hex_fd.Thm_GlobalTheory_LFun_IntPtsUnitary_isCompact_intL
-- name    : GlobalTheory.LFun.IntPtsUnitary.isCompact_intL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:55:40.558265+00:00
-- url     : https://prove2.me/theorems/9cfd9e6f-833b-4f81-8371-cca5fe5426c7
-- title:
--   Int Pts Unitary: is Compact int L
-- statement:
--   The Int Pts Unitary construction uses the is Compact int L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsOpenIsCompactUnitaryIntegralPoints.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsOpenIsCompactUnitaryIntegralPoints.lean#L47-L58

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.IntPtsUnitary
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.LFun.IntPtsUnitary.isCompact_intL [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) :
    IsCompact (intL L : Set L) := by sorry
