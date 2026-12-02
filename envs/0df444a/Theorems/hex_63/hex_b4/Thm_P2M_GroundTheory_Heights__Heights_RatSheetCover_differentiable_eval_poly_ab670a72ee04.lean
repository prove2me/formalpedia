-- Prove2me | Theorems.hex_63.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiable_eval_poly_ab670a72ee04
-- name    : P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiable_eval_poly_ab670a72ee04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:40.139322+00:00
-- url     : https://prove2.me/theorems/63b4f030-84ac-5a6d-9695-92a058157066
-- title:
--   P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable eval poly ab670a72ee04: P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable eval poly ab670a72ee04
-- statement:
--   The P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable eval poly ab670a72ee04 construction uses the P2 M Ground Theory Heights  Heights Rat Sheet Cover differentiable eval poly ab670a72ee04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatSheetCover.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatSheetCover.lean#L21-L25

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

theorem P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiable_eval_poly_ab670a72ee04 (g : MvPolynomial (Fin n) ℂ) : Differentiable ℂ (fun x => eval x g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RatSheetCover».«differentiable_eval_poly» := P2M_GroundTheory_Heights__Heights_RatSheetCover_differentiable_eval_poly_ab670a72ee04
