-- Prove2me | Theorems.hex_84.hex_44.Thm_P2M_GroundTheory_Heights__Heights_RatSheetCover_exists_ratSheet_8128189402a0
-- name    : P2M_GroundTheory_Heights__Heights_RatSheetCover_exists_ratSheet_8128189402a0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:22.304435+00:00
-- url     : https://prove2.me/theorems/84447a6c-03e8-5421-9750-291515c767c4
-- title:
--   P2 M Ground Theory Heights  Heights Rat Sheet Cover exists rat Sheet 8128189402a0: P2 M Ground Theory Heights  Heights Rat Sheet Cover exists rat Sheet 8128189402a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Rat Sheet Cover exists rat Sheet 8128189402a0 construction uses the P2 M Ground Theory Heights  Heights Rat Sheet Cover exists rat Sheet 8128189402a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatSheetCover.lean#L40-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatSheetCover.lean#L40-L94

import Mathlib
import Definitions.hex_ed.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatSheetCover
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_75.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalOpenMapping
import Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelOpenMapping
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_6d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PRatSheetCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open GroundTheory.Heights₂.Heights.RatSheetCover
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_RatSheetCover_exists_ratSheet_8128189402a0 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {p : Fin d → MvPolynomial (Fin n) ℂ} {q : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ}
    {σ : (Fin d → ℂ) → Fin n → ℂ} (hσ : IsSheetAt J A x σ) (hq : eval x q ≠ 0)
    (hinj : Function.Injective (fderiv ℂ (fun t => RatChart.ratMap p q (σ t)) (A *ᵥ x))) :
    ∃ s, RatChart.IsRatSheetAt J p q x s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RatSheetCover».«exists_ratSheet» := P2M_GroundTheory_Heights__Heights_RatSheetCover_exists_ratSheet_8128189402a0
