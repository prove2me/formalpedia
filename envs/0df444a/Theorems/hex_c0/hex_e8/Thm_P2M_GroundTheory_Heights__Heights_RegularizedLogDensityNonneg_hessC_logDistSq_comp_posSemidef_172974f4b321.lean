-- Prove2me | Theorems.hex_c0.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_RegularizedLogDensityNonneg_hessC_logDistSq_comp_posSemidef_172974f4b321
-- name    : P2M_GroundTheory_Heights__Heights_RegularizedLogDensityNonneg_hessC_logDistSq_comp_posSemidef_172974f4b321
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:34.156472+00:00
-- url     : https://prove2.me/theorems/c0e837d0-cf1e-5acd-af09-034a2a0bac89
-- title:
--   P2 M Ground Theory Heights  Heights Regularized Log Density Nonneg hess C log Dist Sq comp pos Semidef 172974f4b321: P2 M Ground Theory Heights  Heights Regularized Log Density Nonneg hess C log Dist
-- statement:
--   The P2 M Ground Theory Heights  Heights Regularized Log Density Nonneg hess C log Dist Sq comp pos Semidef 172974f4b321 construction uses the P2 M Ground Theory Heights  Heights Regularized Log Density Nonneg hess C log Dist Sq comp pos Semidef 172974f4b321 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegLogDensNonneg.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegLogDensNonneg.lean#L21-L44

import Mathlib
import Definitions.hex_a5.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegLogDensNonneg
import Definitions.hex_7a.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegDensNonneg
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLogDensNonneg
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
open Matrix ComplexSets
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.RegularizedLogDensityNonneg

theorem P2M_GroundTheory_Heights__Heights_RegularizedLogDensityNonneg_hessC_logDistSq_comp_posSemidef_172974f4b321 {n e : ℕ} (x : Fin n → ℂ) (s : (Fin e → ℂ) → Fin n → ℂ)
    (y : Fin e → ℂ) (han : AnalyticAt ℂ s y) (hne : s y ≠ x) :
    (ReciprocityTheory.AnForm.hessC (logDistSq x ∘ s) y).PosSemidef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegularizedLogDensityNonneg».«hessC_logDistSq_comp_posSemidef» := P2M_GroundTheory_Heights__Heights_RegularizedLogDensityNonneg_hessC_logDistSq_comp_posSemidef_172974f4b321
