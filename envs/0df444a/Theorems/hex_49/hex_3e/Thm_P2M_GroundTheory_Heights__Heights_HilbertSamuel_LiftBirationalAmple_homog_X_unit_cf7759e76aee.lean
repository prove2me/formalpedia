-- Prove2me | Theorems.hex_49.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_homog_X_unit_cf7759e76aee
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_homog_X_unit_cf7759e76aee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:38.122058+00:00
-- url     : https://prove2.me/theorems/493e4c20-b384-5f73-bb9f-66c21b9c4c7c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample homog X unit cf7759e76aee: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample homog X unit cf7759e76aee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample homog X unit cf7759e76aee construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample homog X unit cf7759e76aee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L110-L115

import Mathlib
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalAmple
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] {J : Type} [Fintype J] (z : (Σ _ : Unit, J) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_homog_X_unit_cf7759e76aee (j : J) : IsMultiHomog (X ⟨(), j⟩ : MRing (fun _ : Unit => J)) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalAmple».«homog_X_unit» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_homog_X_unit_cf7759e76aee
