-- Prove2me | Theorems.hex_bd.hex_78.Thm_P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_posSemidef_hessC_logReg_comp_b60130f89fe2
-- name    : P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_posSemidef_hessC_logReg_comp_b60130f89fe2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:52.248752+00:00
-- url     : https://prove2.me/theorems/bd784bc0-6ffa-539a-986a-c872a0c3b994
-- title:
--   P2 M Ground Theory Heights  Heights Regularized Form Comparison pos Semidef hess C log Reg comp b60130f89fe2: P2 M Ground Theory Heights  Heights Regularized Form Comparison pos Semidef hess C log Reg
-- statement:
--   The P2 M Ground Theory Heights  Heights Regularized Form Comparison pos Semidef hess C log Reg comp b60130f89fe2 construction uses the P2 M Ground Theory Heights  Heights Regularized Form Comparison pos Semidef hess C log Reg comp b60130f89fe2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFormCompare.lean#L18-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFormCompare.lean#L18-L63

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

theorem P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_posSemidef_hessC_logReg_comp_b60130f89fe2 {n D : ℕ} (u : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε)
    (s : (Fin D → ℂ) → Fin n → ℂ) (y : Fin D → ℂ) (hs : AnalyticAt ℂ s y) :
    (hessC (logReg u ε ∘ s) y).PosSemidef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegularizedFormComparison».«posSemidef_hessC_logReg_comp» := P2M_GroundTheory_Heights__Heights_RegularizedFormComparison_posSemidef_hessC_logReg_comp_b60130f89fe2
