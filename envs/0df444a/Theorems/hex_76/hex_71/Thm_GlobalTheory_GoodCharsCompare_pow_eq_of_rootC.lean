-- Prove2me | Theorems.hex_76.hex_71.Thm_GlobalTheory_GoodCharsCompare_pow_eq_of_rootC
-- name    : GlobalTheory.GoodCharsCompare.pow_eq_of_rootC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:25.631435+00:00
-- url     : https://prove2.me/theorems/76712eb6-e39e-5f08-a61c-5abd28f75d7e
-- title:
--   Good Chars Compare: pow eq of root C
-- statement:
--   The Good Chars Compare construction uses the pow eq of root C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L241-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L241-L245

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.pow_eq_of_rootC {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ^ (g ^ d - 1) = 1) {a b : ℕ}
    (h : rootC (g ^ d - 1) ^ a = rootC (g ^ d - 1) ^ b) : z ^ a = z ^ b := by sorry
