-- Prove2me | Theorems.hex_54.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_sheet_nhds_e46767207946
-- name    : P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_sheet_nhds_e46767207946
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:11:28.476419+00:00
-- url     : https://prove2.me/theorems/54eb10f6-9811-4c23-b644-767a72c7885d
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Only Null exists sheet nhds e46767207946: P2 M Ground Theory Heights  Heights Sheet Only Null exists sheet nhds e46767207946
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Only Null exists sheet nhds e46767207946 construction uses the P2 M Ground Theory Heights  Heights Sheet Only Null exists sheet nhds e46767207946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetOnlyNull.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetOnlyNull.lean#L54-L71

import Mathlib
import Definitions.hex_a4.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetOnlyNull
import Definitions.hex_ac.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFiniteMapOpen
import Definitions.hex_f9.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCriticalImageNull
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.SheetOnlyNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_sheet_nhds_e46767207946 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (x : Fin n → ℂ) :
    ∃ (s : (Fin d → ℂ) → Fin n → ℂ) (U : Set (Fin d → ℂ)) (W : Set (Fin n → ℂ)),
      IsOpen U ∧ IsOpen W ∧ DifferentiableOn ℂ s U ∧
      (∀ x' ∈ zeroSet J ∩ W, A *ᵥ x' ∈ U ∧ IsSheetAt J A x' s) ∧
      ((∃ s, IsSheetAt J A x s) → x ∈ W) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetOnlyNull».«exists_sheet_nhds» := P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_sheet_nhds_e46767207946
