-- Prove2me | Theorems.hex_a4.hex_47.Thm_GlobalTheory_Glue_EvTwist_isInt_of_pow
-- name    : GlobalTheory.Glue.EvTwist.isInt_of_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:09:50.450015+00:00
-- url     : https://prove2.me/theorems/a44755cd-ebec-4d66-85b0-d07d8e0d35f1
-- title:
--   Ev Twist: is Int of pow
-- statement:
--   The Ev Twist construction uses the is Int of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgZpOfPow.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgZpOfPow.lean#L47-L48

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvTwist
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.Glue.EvTwist.isInt_of_pow {z : Ω} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) : IsInt p z := by sorry
