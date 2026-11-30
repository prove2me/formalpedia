-- Prove2me | Theorems.hex_96.hex_87.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_differentiableOn_tau_0f4afe44c18d
-- name    : P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_differentiableOn_tau_0f4afe44c18d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:21:05.279396+00:00
-- url     : https://prove2.me/theorems/9687dcc5-9f4e-589d-8f3b-20b29a943de6
-- title:
--   P2 M Ground Theory Heights  Heights Chart Change Sheet Null differentiable On tau 0f4afe44c18d: P2 M Ground Theory Heights  Heights Chart Change Sheet Null differentiable On tau 0f4afe44c18d
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Change Sheet Null differentiable On tau 0f4afe44c18d construction uses the P2 M Ground Theory Heights  Heights Chart Change Sheet Null differentiable On tau 0f4afe44c18d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PChartChangeSheetNull.lean#L69-L74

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

theorem P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_differentiableOn_tau_0f4afe44c18d {Us : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ} {U : Set (Fin n → ℂ)}
    {Ψ : (Fin n → ℂ) → Fin n → ℂ} (u : Fin n → ℂ) (A' : Matrix (Fin d) (Fin n) ℂ)
    (hsd : DifferentiableOn ℂ s Us) (hΨ : DifferentiableOn ℂ Ψ U) :
    DifferentiableOn ℂ (fun w => A' *ᵥ Ψ (s w)) (Us ∩ s ⁻¹' (U ∩ {x | linEval u x ≠ 0})) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartChangeSheetNull».«differentiableOn_tau» := P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_differentiableOn_tau_0f4afe44c18d
