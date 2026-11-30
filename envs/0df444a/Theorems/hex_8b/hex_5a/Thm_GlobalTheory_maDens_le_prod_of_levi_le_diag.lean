-- Prove2me | Theorems.hex_8b.hex_5a.Thm_GlobalTheory_maDens_le_prod_of_levi_le_diag
-- name    : GlobalTheory.maDens_le_prod_of_levi_le_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:35:07.192468+00:00
-- url     : https://prove2.me/theorems/8b5a3853-db51-4dfa-b4a0-322143bc9747
-- title:
--   Global Theory: ma Dens le prod of levi le diag
-- statement:
--   The Global Theory construction uses the ma Dens le prod of levi le diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereDensityBound.lean#L15-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereDensityBound.lean#L15-L58

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_e4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm
open GlobalTheory
open scoped ComplexOrder
open Matrix

theorem GlobalTheory.maDens_le_prod_of_levi_le_diag {e : ℕ} (f : (Fin e → ℂ) → ℝ) (z : Fin e → ℂ)
    (c : Fin e → ℝ) (hf : ContDiffAt ℝ 2 f z) (hpos : ∀ w, 0 ≤ levi f z w)
    (hle : ∀ w, levi f z w ≤ ∑ k, c k * ‖w k‖ ^ 2) :
    maDens (fun _ => f) z ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e * ∏ k, c k := by sorry
