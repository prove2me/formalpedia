-- Prove2me | Theorems.hex_95.hex_39.Thm_GroundTheory_Automorphic_ArchWhittaker_isSmoothVector_wProj
-- name    : GroundTheory.Automorphic.ArchWhittaker.isSmoothVector_wProj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:44:44.772883+00:00
-- url     : https://prove2.me/theorems/95398050-a89f-59c7-af0a-b0ec43627e38
-- title:
--   Arch Whittaker: is Smooth Vector w Proj
-- statement:
--   The Arch Whittaker construction uses the is Smooth Vector w Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L210-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L210-L236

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
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.isSmoothVector_wProj {w : H} (hw : hGL2.IsSmoothVector (BanachRep.ofUnitary σ) w) (j : ℤ) :
    hGL2.IsSmoothVector (BanachRep.ofUnitary σ) (wProj σ j w) := by sorry
