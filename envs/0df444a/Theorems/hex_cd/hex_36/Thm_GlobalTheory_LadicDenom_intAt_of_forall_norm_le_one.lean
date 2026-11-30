-- Prove2me | Theorems.hex_cd.hex_36.Thm_GlobalTheory_LadicDenom_intAt_of_forall_norm_le_one
-- name    : GlobalTheory.LadicDenom.intAt_of_forall_norm_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:48:29.123113+00:00
-- url     : https://prove2.me/theorems/cd361466-1426-5be4-b5f9-00bcaaf73fb4
-- title:
--   Ladic Denom: int At of forall norm le one
-- statement:
--   The Ladic Denom construction uses the int At of forall norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L93-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L93-L135

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Polynomial IntermediateField
open GlobalTheory GlobalTheory.LadicDenom

theorem GlobalTheory.LadicDenom.intAt_of_forall_norm_le_one (l : ℕ) [hl : Fact l.Prime] (α : algebraicClosure ℚ ℂ)
    (h : ∀ lam : algebraicClosure ℚ ℂ →+* ℂ_[l], ‖lam α‖ ≤ 1) : IntAt l (α : ℂ) := by sorry
