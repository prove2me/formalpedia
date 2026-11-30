-- Prove2me | Theorems.hex_b7.hex_50.Thm_GlobalTheory_LangWitt_constantCoeff_frobenius
-- name    : GlobalTheory.LangWitt.constantCoeff_frobenius
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:19.026767+00:00
-- url     : https://prove2.me/theorems/b7502fa3-920d-5b9d-b8e9-8c25973e5f63
-- title:
--   Lang Witt: constant Coeff frobenius
-- statement:
--   The Lang Witt construction uses the constant Coeff frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean#L59-L62

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p

theorem GlobalTheory.LangWitt.constantCoeff_frobenius (x : 𝕎 k) :
    WittVector.constantCoeff (WittVector.frobenius x) = frobenius k p (WittVector.constantCoeff x) := by sorry
