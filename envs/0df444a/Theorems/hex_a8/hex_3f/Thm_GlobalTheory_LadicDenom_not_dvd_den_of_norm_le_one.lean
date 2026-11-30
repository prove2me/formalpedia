-- Prove2me | Theorems.hex_a8.hex_3f.Thm_GlobalTheory_LadicDenom_not_dvd_den_of_norm_le_one
-- name    : GlobalTheory.LadicDenom.not_dvd_den_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:49:03.270679+00:00
-- url     : https://prove2.me/theorems/a83f58e1-fc46-5ad6-8cfe-fa66b26d12bb
-- title:
--   Ladic Denom: not dvd den of norm le one
-- statement:
--   The Ladic Denom construction uses the not dvd den of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddi.lean#L28-L46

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

theorem GlobalTheory.LadicDenom.not_dvd_den_of_norm_le_one (l : ℕ) [hl : Fact l.Prime] (q : ℚ) (h : ‖(q : ℚ_[l])‖ ≤ 1) : ¬ l ∣ q.den := by sorry
