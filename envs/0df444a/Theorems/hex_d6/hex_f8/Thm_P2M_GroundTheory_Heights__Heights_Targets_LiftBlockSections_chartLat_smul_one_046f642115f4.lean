-- Prove2me | Theorems.hex_d6.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_chartLat_smul_one_046f642115f4
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_chartLat_smul_one_046f642115f4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:42.060682+00:00
-- url     : https://prove2.me/theorems/d6f89d38-ee72-5750-8ff7-0de62a183696
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Sections chart Lat smul one 046f642115f4: P2 M Ground Theory Heights  Heights Targets Lift Block Sections chart Lat smul one 046f642115f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Sections chart Lat smul one 046f642115f4 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Sections chart Lat smul one 046f642115f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L20-L26

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_chartLat_smul_one_046f642115f4 (y : (Σ k, ι k) → Ω) (m : ℕ) (b : K → ℤ) :
    chartLat y (m • b) 1 = chartLat y b m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockSections».«chartLat_smul_one» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_chartLat_smul_one_046f642115f4
