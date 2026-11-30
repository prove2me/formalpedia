-- Prove2me | Theorems.hex_84.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegularFibre_applies_to_point_6c8e034b0df9
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ProjRegularFibre_applies_to_point_6c8e034b0df9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:51:20.646969+00:00
-- url     : https://prove2.me/theorems/84720fb5-c5b7-554c-8115-12fbaa159c57
-- title:
--   P2 M Ground Theory Heights  Heights Targets Proj Regular Fibre applies to point 6c8e034b0df9: P2 M Ground Theory Heights  Heights Targets Proj Regular Fibre applies to point 6c8e034b0df9
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Proj Regular Fibre applies to point 6c8e034b0df9 construction uses the P2 M Ground Theory Heights  Heights Targets Proj Regular Fibre applies to point 6c8e034b0df9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/DivPushResSideInhabitants.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/DivPushResSideInhabitants.lean#L143-L148

import Mathlib
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_93.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_KerEqBotOfCoord
import Definitions.hex_52.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsPushForwardOpen
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
import Definitions.hex_27.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularFibre
import Definitions.hex_2b.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularDens
import Definitions.hex_a2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_DivPushResSideInhabitants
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M

theorem P2M_GroundTheory_Heights__Heights_Targets_ProjRegularFibre_applies_to_point_6c8e034b0df9 (h : ProjRegularFibre.Statement) :
    ∀ᵐ y, ((projCoord ProjectiveLineResolution.res ProjRegular.projFirstCoordinate ∘ Subtype.val : ProjRegular.pointV → Fin 0 → ℂ)
      ⁻¹' {y} ∩ projRegular ProjectiveLineResolution.res ProjRegular.projFirstCoordinate (ptAtlas ProjRegular.pointV)).Finite := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ProjRegularFibre».«applies_to_point» := P2M_GroundTheory_Heights__Heights_Targets_ProjRegularFibre_applies_to_point_6c8e034b0df9
