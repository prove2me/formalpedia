-- Prove2me | Theorems.hex_82.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_sheet_energy_9bcb421e6557
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandEnergy_sheet_energy_9bcb421e6557
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:27.066256+00:00
-- url     : https://prove2.me/theorems/826d555d-fc61-5406-a5ef-68c2ee8349a0
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Energy sheet energy 9bcb421e6557: P2 M Ground Theory Heights  Heights Slice Band Energy sheet energy 9bcb421e6557
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Energy sheet energy 9bcb421e6557 construction uses the P2 M Ground Theory Heights  Heights Slice Band Energy sheet energy 9bcb421e6557 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L53-L68

import Mathlib
import Definitions.hex_86.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandEnergy
import Definitions.hex_5d.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandAbsEnergy
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormEnergyDensNonneg
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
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
open GroundTheory.Heights₂.Heights.SliceBandEnergy
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceBandEnergy_sheet_energy_9bcb421e6557 {e : ℕ} (T : (Fin n → ℂ) → ℝ) (s : (Fin (e + 1) → ℂ) → Fin n → ℂ)
    (y : Fin (e + 1) → ℂ) (hT : ContDiffAt ℝ 2 (T ∘ s) y) (c : ℝ) :
    c * maDens (fun k => vecCons (fun x => T x ^ 2 / 2) (fun (_ : Fin e) x => T x) k ∘ s) y -
        c * T (s y) * maDens (fun k => (fun (_ : Fin (e + 1)) x => T x) k ∘ s) y =
      c * gradDens (fun _ : Fin e => T ∘ s) (T ∘ s) (T ∘ s) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandEnergy».«sheet_energy» := P2M_GroundTheory_Heights__Heights_SliceBandEnergy_sheet_energy_9bcb421e6557
