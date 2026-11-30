-- Prove2me | Theorems.hex_8c.hex_91.Thm_GlobalTheory_addVal_inv_pow_mul
-- name    : GlobalTheory.addVal_inv_pow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:05.521553+00:00
-- url     : https://prove2.me/theorems/8c9190b0-0549-5b77-8d96-143ac5ffc0b9
-- title:
--   Global Theory: add Val inv pow mul
-- statement:
--   The Global Theory construction uses the add Val inv pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationOfLsmulShift.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationOfLsmulShift.lean#L10-L26

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_d3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationOfLsmulShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

theorem GlobalTheory.addVal_inv_pow_mul {C : Type} [Field C] (w : Valuation C ℝ≥0) (ℓ : C)
    (h0 : 0 < w ℓ) (h1 : w ℓ < 1) {d c : C} (hd : d ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    addVal w ℓ (d⁻¹ ^ n * c) = addVal w ℓ c - (n : ℝ) * addVal w ℓ d := by sorry
