-- Prove2me | Theorems.hex_4c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefWeight_smooth_e60ff7c5822c
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefWeight_smooth_e60ff7c5822c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:33.86265+00:00
-- url     : https://prove2.me/theorems/4cfda4db-d624-5ebd-84db-21970499686e
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Family coef Weight smooth e60ff7c5822c: P2 M Ground Theory Heights  Heights Analytic Limit Family coef Weight smooth e60ff7c5822c
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Family coef Weight smooth e60ff7c5822c construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Family coef Weight smooth e60ff7c5822c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L295-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L295-L298

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefWeight_smooth_e60ff7c5822c (F : Family A) (x : Option (Fin F.m) → ℝ) {t : ℝ}
    (ht : F.Admissible t) : A.Smooth (F.coefWeight x t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«Family».«coefWeight_smooth» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefWeight_smooth_e60ff7c5822c
