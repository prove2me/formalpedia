-- Prove2me | Theorems.hex_8b.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_hess_bound_a8ae297ba782
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_hess_bound_a8ae297ba782
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:36.049416+00:00
-- url     : https://prove2.me/theorems/8b010f42-81bf-5ec5-9e44-60491ac0066c
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta hess bound a8ae297ba782: P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta hess bound a8ae297ba782
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta hess bound a8ae297ba782 construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta hess bound a8ae297ba782 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L450-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L450-L473

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_hess_bound_a8ae297ba782 (j k : Fin 2) : ∃ M : ℝ, ∀ x ∈ cpMid j ∩ cpMid k,
    ‖fderiv ℝ (fderiv ℝ (cpEta j ∘ (sChart k).symm)) (sChart k x)‖ ≤ M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«cpEta_hess_bound» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_hess_bound_a8ae297ba782
