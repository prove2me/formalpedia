-- Prove2me | Theorems.hex_92.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_sheet_identity_ed60f1ec7bb6
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutChain_sheet_identity_ed60f1ec7bb6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:25.615128+00:00
-- url     : https://prove2.me/theorems/920e685a-c024-50e9-a7a0-3649d35a5302
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Chain sheet identity ed60f1ec7bb6: P2 M Ground Theory Heights  Heights Slice Cut Chain sheet identity ed60f1ec7bb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Chain sheet identity ed60f1ec7bb6 construction uses the P2 M Ground Theory Heights  Heights Slice Cut Chain sheet identity ed60f1ec7bb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L81-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L81-L116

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

theorem P2M_GroundTheory_Heights__Heights_SliceCutChain_sheet_identity_ed60f1ec7bb6 {n e : ℕ} (h : HermNorm n) (k : ℕ) (s : (Fin (e + 1) → ℂ) → Fin n → ℂ)
    (y : Fin (e + 1) → ℂ) (hx0 : s y ≠ 0) (hs : ContDiffAt ℝ 2 s y) :
    maDens (fun i => (vecCons (sliceCut h k) fun _ x => Real.log (h.dualNorm x) :
        Fin (e + 1) → (Fin n → ℂ) → ℝ) i ∘ s) y =
      -((k : ℝ) + 1)⁻¹ * deriv Real.smoothTransition (2 - Real.log (h.dualNorm (s y)) / ((k : ℝ) + 1)) *
          maDens (fun i => (fun _ x => Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) i ∘ s) y +
        ((k : ℝ) + 1)⁻¹ ^ 2 *
          deriv (deriv Real.smoothTransition) (2 - Real.log (h.dualNorm (s y)) / ((k : ℝ) + 1)) *
          (maDens (fun i => (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x =>
              Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) i ∘ s) y -
            Real.log (h.dualNorm (s y)) *
              maDens (fun i => (fun _ x => Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) i ∘ s) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutChain».«sheet_identity» := P2M_GroundTheory_Heights__Heights_SliceCutChain_sheet_identity_ed60f1ec7bb6
