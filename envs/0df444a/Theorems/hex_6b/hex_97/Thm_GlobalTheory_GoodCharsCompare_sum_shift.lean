-- Prove2me | Theorems.hex_6b.hex_97.Thm_GlobalTheory_GoodCharsCompare_sum_shift
-- name    : GlobalTheory.GoodCharsCompare.sum_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:44:18.865353+00:00
-- url     : https://prove2.me/theorems/6b97e82b-0dc7-5896-a55f-e79c583ed5e3
-- title:
--   Good Chars Compare: sum shift
-- statement:
--   The Good Chars Compare construction uses the sum shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L443-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L443-L470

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

theorem GlobalTheory.GoodCharsCompare.sum_shift {z : ℂ} {m e : ℕ} (h : z ^ (m * g ^ e) = z ^ m) (j : ℕ) :
    ∑ i ∈ Finset.range e, (z ^ g ^ j) ^ (m * g ^ i) = ∑ i ∈ Finset.range e, z ^ (m * g ^ i) := by sorry
