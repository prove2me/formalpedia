-- Prove2me | Theorems.hex_71.hex_be.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_term_bound_325aab8cf6d8
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_term_bound_325aab8cf6d8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:04.469527+00:00
-- url     : https://prove2.me/theorems/71becd26-4c9b-5e96-a50d-f2c359ac3c89
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous term bound 325aab8cf6d8: P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous term bound 325aab8cf6d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous term bound 325aab8cf6d8 construction uses the P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous term bound 325aab8cf6d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L141-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L141-L166

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
import Theorems.hex_74.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_term_bound_3573df0163f5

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
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_term_bound_325aab8cf6d8 {D : ℕ} (h : HermNorm n) (u : Fin n → ℂ) {ε δ K C a : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (ha : |a| ≤ C) {s : (Fin (D + 1) → ℂ) → Fin n → ℂ} {U : Set (Fin (D + 1) → ℂ)} {y : Fin (D + 1) → ℂ}
    (hU : IsOpen U) (hyU : y ∈ U) (hs : DifferentiableOn ℂ s U) (hs0 : s y ≠ 0)
    (hK : |ReciprocityTheory.AnForm.maDens (Fin.cons (fsSq h u ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
            K * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ∧
          |ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => fsSq h u (s z) ^ 2 / 2)
              fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
            K * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y|) :
    |a * ReciprocityTheory.AnForm.maDens (Fin.cons (fsLogReg h u ε ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
      C * ((δ⁻¹ + (δ ^ 2)⁻¹) * K) *
        |1 * ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegMassContinuous».«term_bound» := P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_term_bound_325aab8cf6d8
