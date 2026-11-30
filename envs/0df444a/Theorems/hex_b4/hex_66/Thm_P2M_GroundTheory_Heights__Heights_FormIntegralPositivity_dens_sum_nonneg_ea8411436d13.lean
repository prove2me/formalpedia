-- Prove2me | Theorems.hex_b4.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13
-- name    : P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:43:11.785296+00:00
-- url     : https://prove2.me/theorems/b4663878-edf3-4eb8-ae1d-8f5d711b426d
-- title:
--   P2 M Ground Theory Heights  Heights Form Integral Positivity dens sum nonneg ea8411436d13: P2 M Ground Theory Heights  Heights Form Integral Positivity dens sum nonneg ea8411436d13
-- statement:
--   The P2 M Ground Theory Heights  Heights Form Integral Positivity dens sum nonneg ea8411436d13 construction uses the P2 M Ground Theory Heights  Heights Form Integral Positivity dens sum nonneg ea8411436d13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntPos.lean#L61-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntPos.lean#L61-L93

import Mathlib
import Definitions.hex_b8.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsGreenReg
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_14.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FsLogRegBasic
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.FormIntegralPositivity
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13 (hD : SheetLogNormDens.Statement) (h : HermNorm n) (u' : Fin n → ℂ) {ε : ℝ}
    (hε : 0 < ε) {e : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    {x : Fin n → ℂ} {s : (Fin (e + 1) → ℂ) → Fin n → ℂ} (hs : IsSheetAt J A x s) (hx : x ≠ 0) :
    0 ≤ maDens (fun k => vecCons (fsLogReg h u' ε) (fun _ z => Real.log (h.dualNorm z)) k ∘ s) (A *ᵥ x) +
      maDens (fun k => (fun (_ : Fin (e + 1)) z => Real.log (h.dualNorm z)) k ∘ s) (A *ᵥ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FormIntegralPositivity».«dens_sum_nonneg» := P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13
