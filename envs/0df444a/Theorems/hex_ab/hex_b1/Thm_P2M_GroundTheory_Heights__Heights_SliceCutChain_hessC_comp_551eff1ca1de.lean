-- Prove2me | Theorems.hex_ab.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_hessC_comp_551eff1ca1de
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutChain_hessC_comp_551eff1ca1de
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:36:32.642133+00:00
-- url     : https://prove2.me/theorems/abb1d831-b423-58f8-b374-3ac19e939ee6
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Chain hess C comp 551eff1ca1de: P2 M Ground Theory Heights  Heights Slice Cut Chain hess C comp 551eff1ca1de
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Chain hess C comp 551eff1ca1de construction uses the P2 M Ground Theory Heights  Heights Slice Cut Chain hess C comp 551eff1ca1de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L23-L41

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp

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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutChain

theorem P2M_GroundTheory_Heights__Heights_SliceCutChain_hessC_comp_551eff1ca1de {D : ℕ} (ρ : ℝ → ℝ) (ψ : (Fin D → ℂ) → ℝ) (y : Fin D → ℂ)
    (hρ : ContDiffAt ℝ 2 ρ (ψ y)) (hψ : ContDiffAt ℝ 2 ψ y) :
    hessC (fun w => ρ (ψ w)) y =
      ((deriv ρ (ψ y) - deriv (deriv ρ) (ψ y) * ψ y : ℝ) : ℂ) • hessC ψ y +
        ((deriv (deriv ρ) (ψ y) : ℝ) : ℂ) • hessC (fun w => ψ w ^ 2 / 2) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutChain».«hessC_comp» := P2M_GroundTheory_Heights__Heights_SliceCutChain_hessC_comp_551eff1ca1de
