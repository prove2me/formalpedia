-- Prove2me | Theorems.hex_76.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_var_b6c05d45b4c4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_var_b6c05d45b4c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:40:39.586217+00:00
-- url     : https://prove2.me/theorems/7640abe8-2b45-463a-9494-0a09adbbf4b3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat var b6c05d45b4c4: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat var b6c05d45b4c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat var b6c05d45b4c4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat var b6c05d45b4c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L68-L75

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  (y : (Σ k, ι k) → Ω)
variable {y}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_var_b6c05d45b4c4 [DecidableEq K] (p : Σ k, ι k) : y p ∈ chartLat y (Pi.single p.1 1) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalAmple».«chartLat_var» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_var_b6c05d45b4c4
