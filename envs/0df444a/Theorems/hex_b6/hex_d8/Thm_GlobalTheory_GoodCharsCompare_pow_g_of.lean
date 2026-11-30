-- Prove2me | Theorems.hex_b6.hex_d8.Thm_GlobalTheory_GoodCharsCompare_pow_g_of
-- name    : GlobalTheory.GoodCharsCompare.pow_g_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:41:14.703898+00:00
-- url     : https://prove2.me/theorems/b6d8be14-e625-5317-957d-4b3af8a1029a
-- title:
--   Good Chars Compare: pow g of
-- statement:
--   The Good Chars Compare construction uses the pow g of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L191-L193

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
open Polynomial
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.pow_g_of {y : _root_.Formalism.CyclotomicNorms.Fbar g} {d : ℕ} (h : y ^ (g ^ d - 1) = 1) :
    y ^ g ^ d = y := by sorry
