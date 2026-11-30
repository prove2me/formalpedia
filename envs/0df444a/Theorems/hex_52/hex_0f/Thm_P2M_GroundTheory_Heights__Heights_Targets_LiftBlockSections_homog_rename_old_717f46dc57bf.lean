-- Prove2me | Theorems.hex_52.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_homog_rename_old_717f46dc57bf
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_homog_rename_old_717f46dc57bf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:44:10.267166+00:00
-- url     : https://prove2.me/theorems/520f4a81-e586-4c90-b45f-b6cc4e0b4124
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Sections homog rename old 717f46dc57bf: P2 M Ground Theory Heights  Heights Targets Lift Block Sections homog rename old 717f46dc57bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Sections homog rename old 717f46dc57bf construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Sections homog rename old 717f46dc57bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L72-L85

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_homog_rename_old_717f46dc57bf (r : ℕ) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    IsMultiHomog (rename (oldEmb (ι := ι) r) g) (fun o => Option.elim o 0 d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockSections».«homog_rename_old» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_homog_rename_old_717f46dc57bf
