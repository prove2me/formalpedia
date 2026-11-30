-- Prove2me | Theorems.hex_9b.hex_10.Thm_GlobalTheory_PowerSumSmul_DegData_smul
-- name    : GlobalTheory.PowerSumSmul.DegData.smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:07:39.355206+00:00
-- url     : https://prove2.me/theorems/9b106218-ebfc-4c1b-ab0c-101686451450
-- title:
--   Deg Data: smul
-- statement:
--   The Deg Data construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L41-L48

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.PowerSumSmul.DegData.smul {j : ℕ} {q : ℝ} {r : ι → Fin N → ℝ} (h : DegData j q r) {c : ℝ} (hc : 0 ≤ c) :
    DegData j q (fun τ i => c * r τ i) := by sorry
