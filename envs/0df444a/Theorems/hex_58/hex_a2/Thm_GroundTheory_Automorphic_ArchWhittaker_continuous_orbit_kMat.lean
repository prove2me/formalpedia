-- Prove2me | Theorems.hex_58.hex_a2.Thm_GroundTheory_Automorphic_ArchWhittaker_continuous_orbit_kMat
-- name    : GroundTheory.Automorphic.ArchWhittaker.continuous_orbit_kMat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:23.307797+00:00
-- url     : https://prove2.me/theorems/58a2e0d2-1fa0-499b-9d7b-1e5f97197cac
-- title:
--   Arch Whittaker: continuous orbit k Mat
-- statement:
--   The Arch Whittaker construction uses the continuous orbit k Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L66-L67

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.continuous_orbit_kMat (x : H) : Continuous fun θ : ℝ => σ (kMat θ) x := by sorry
