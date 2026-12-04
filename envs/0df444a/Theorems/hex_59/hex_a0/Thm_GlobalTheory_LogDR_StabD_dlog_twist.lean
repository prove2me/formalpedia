-- Prove2me | Theorems.hex_59.hex_a0.Thm_GlobalTheory_LogDR_StabD_dlog_twist
-- name    : GlobalTheory.LogDR.StabD.dlog_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:49.368258+00:00
-- url     : https://prove2.me/theorems/59a08217-a973-5214-aa0a-95c9e46a785d
-- title:
--   Stab D: dlog twist
-- statement:
--   The Stab D construction uses the dlog twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFormsDifferentialClosed.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFormsDifferentialClosed.lean#L100-L103

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_be.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFormsDifferentialClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabD
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.StabD.dlog_twist (p : ℕ) [CharP K p] {n : ℕ} (x : Fin n → Kˣ) (J : Finset (Fin n)) (t : Kˣ)
    (r : Fin n → ℕ) : dlog (t ^ p * ∏ j ∈ J, x j ^ r j) = ∑ j ∈ J, (r j : K) • dlog (x j) := by sorry
