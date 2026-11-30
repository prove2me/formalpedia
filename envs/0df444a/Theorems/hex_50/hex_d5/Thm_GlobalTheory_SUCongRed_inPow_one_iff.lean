-- Prove2me | Theorems.hex_50.hex_d5.Thm_GlobalTheory_SUCongRed_inPow_one_iff
-- name    : GlobalTheory.SUCongRed.inPow_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:44.818457+00:00
-- url     : https://prove2.me/theorems/50d595af-2d2b-565b-9371-16c29aed0dfa
-- title:
--   SUCong Red: in Pow one iff
-- statement:
--   The SUCong Red construction uses the in Pow one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean#L13-L26

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCongRed
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUCongRed.inPow_one_iff (S : Subring A) (ϖ : A) (hϖ : ϖ ∈ S) (s : S) :
    InPow S ϖ 1 (s : A) ↔ Ideal.Quotient.mk (piIdeal S ϖ) s = 0 := by sorry
