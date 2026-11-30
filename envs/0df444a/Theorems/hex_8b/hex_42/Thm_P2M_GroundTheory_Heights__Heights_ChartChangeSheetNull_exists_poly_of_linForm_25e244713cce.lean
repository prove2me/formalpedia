-- Prove2me | Theorems.hex_8b.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_poly_of_linForm_25e244713cce
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_poly_of_linForm_25e244713cce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:59.130319+00:00
-- url     : https://prove2.me/theorems/8b427f8d-e2f1-505f-b35c-746e1b7adca9
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists poly of lin Form 25e244713cce: P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists poly of lin Form 25e244713cce
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists poly of lin Form 25e244713cce construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists poly of lin Form 25e244713cce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L25-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L25-L53

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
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
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_poly_of_linForm_25e244713cce {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {u : Fin n → ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hu : linForm u ∉ J) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroSet J, linEval u x = 0 → eval (A *ᵥ x) c = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«exists_poly_of_linForm» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_poly_of_linForm_25e244713cce
