-- Prove2me | Theorems.hex_9e.hex_9b.Thm_GlobalTheory_WindowArith_sg_ineq
-- name    : GlobalTheory.WindowArith.sg_ineq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:05.461359+00:00
-- url     : https://prove2.me/theorems/9e9b2e8f-6990-5226-b3a8-929c150abe5c
-- title:
--   Window Arith: sg ineq
-- statement:
--   The Window Arith construction uses the sg ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleLetterDataWindowArithmetic.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleLetterDataWindowArithmetic.lean#L10-L39

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmetic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.WindowArith

theorem GlobalTheory.WindowArith.sg_ineq (l n : ℕ) [NeZero n] (hl : 2 ≤ l) (h : ZMod n → ℕ) (i : ZMod n) :
    h i + sg l h i + 1 ≤ l * (sg l h (i - 1) + 1) := by sorry
