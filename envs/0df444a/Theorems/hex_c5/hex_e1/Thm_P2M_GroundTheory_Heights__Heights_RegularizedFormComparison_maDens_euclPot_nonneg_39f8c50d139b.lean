-- Prove2me | Theorems.hex_c5.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_maDens_euclPot_nonneg_39f8c50d139b
-- name    : P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_maDens_euclPot_nonneg_39f8c50d139b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:07.70873+00:00
-- url     : https://prove2.me/theorems/c5e13f1e-66a8-5bb4-a19a-b53177d8c617
-- title:
--   P2 M Ground Theory Heights  Heights Regularized Form Comparison ma Dens eucl Pot nonneg 39f8c50d139b: P2 M Ground Theory Heights  Heights Regularized Form Comparison ma Dens eucl Pot nonneg 39f8c50d13
-- statement:
--   The P2 M Ground Theory Heights  Heights Regularized Form Comparison ma Dens eucl Pot nonneg 39f8c50d139b construction uses the P2 M Ground Theory Heights  Heights Regularized Form Comparison ma Dens eucl Pot nonneg 39f8c50d139b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFormCompare.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFormCompare.lean#L65-L79

import Mathlib
import Definitions.hex_6d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_df.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegFormCompare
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
open MvPolynomial Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.RegularizedFormComparison
open TubeFormComparison

theorem P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_maDens_euclPot_nonneg_39f8c50d139b {n d : ℕ} (g : (Fin n → ℂ) → ℝ) (s : (Fin (d + 1) → ℂ) → Fin n → ℂ)
    (y : Fin (d + 1) → ℂ) (hs : AnalyticAt ℂ s y) (hM : (hessC (g ∘ s) y).PosSemidef) :
    0 ≤ maDens (fun k => vecCons g (fun _ : Fin d => euclPot) k ∘ s) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegularizedFormComparison».«maDens_euclPot_nonneg» := P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_maDens_euclPot_nonneg_39f8c50d139b
