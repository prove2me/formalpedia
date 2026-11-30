-- Prove2me | Theorems.hex_51.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_sheet_of_det_ne_zero_55f2e126b7a0
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_sheet_of_det_ne_zero_55f2e126b7a0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:01.337133+00:00
-- url     : https://prove2.me/theorems/51ef9a0f-253c-5e54-97a7-b9e9a3849231
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists sheet of det ne zero 55f2e126b7a0: P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists sheet of det ne zero 55f2e126b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists sheet of det ne zero 55f2e126b7a0 construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null exists sheet of det ne zero 55f2e126b7a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L76-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L76-L145

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
import Theorems.hex_32.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_sheet_of_det_ne_zero_08ac665d1d09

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

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_sheet_of_det_ne_zero_55f2e126b7a0 {J J' : Ideal (MvPolynomial (Fin n) ℂ)}
    {A A' : Matrix (Fin d) (Fin n) ℂ} {u u' : Fin n → ℂ} {U U' : Set (Fin n → ℂ)}
    {Φ Ψ : (Fin n → ℂ) → Fin n → ℂ} (hU : IsOpen U) (hU' : IsOpen U')
    (hUsub' : zeroSet J' \ {x | linEval u' x = 0} ⊆ U')
    (hΦ : DifferentiableOn ℂ Φ U') (hΨ : DifferentiableOn ℂ Ψ U)
    (hΦm : Set.MapsTo Φ (zeroSet J' \ {x | linEval u' x = 0}) (zeroSet J \ {x | linEval u x = 0}))
    (hΨm : Set.MapsTo Ψ (zeroSet J \ {x | linEval u x = 0}) (zeroSet J' \ {x | linEval u' x = 0}))
    (hΨΦ : ∀ x ∈ zeroSet J' \ {x | linEval u' x = 0}, Ψ (Φ x) = x)
    (hΦΨ : ∀ x ∈ zeroSet J \ {x | linEval u x = 0}, Φ (Ψ x) = x)
    {x : Fin n → ℂ} (hxu : linEval u x ≠ 0) (hxU : x ∈ U) {s : (Fin d → ℂ) → Fin n → ℂ}
    (hs : IsSheetAt J A x s)
    (hdet : (ReciprocityTheory.AnForm.A.jacC (fun w => A' *ᵥ Ψ (s w)) (A *ᵥ x)).det ≠ 0) :
    ∃ s', IsSheetAt J' A' (Ψ x) s' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«exists_sheet_of_det_ne_zero» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_sheet_of_det_ne_zero_55f2e126b7a0
