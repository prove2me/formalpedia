-- Prove2me | Theorems.hex_64.hex_ab.Thm_GlobalTheory_QLog_HasVal_unique
-- name    : GlobalTheory.QLog.HasVal.unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:57.934257+00:00
-- url     : https://prove2.me/theorems/64ab0843-fe92-5dd1-b963-180fbce8b361
-- title:
--   Has Val: unique
-- statement:
--   The Has Val construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L135-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L135-L148

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique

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
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable (p : ℕ) {B O : Type} (Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q]
variable {Q} {σ : Type} {d : ℕ}
variable {p} {θ : B →+* O}

theorem GlobalTheory.QLog.HasVal.unique [Fintype σ] [DecidableEq σ] (h : IsFrame p Q θ) {z : σ → B}
    {f : MvPowerSeries σ Q} {q q' : Q} (h1 : HasVal p z f q) (h2 : HasVal p z f q') : q = q' := by sorry
