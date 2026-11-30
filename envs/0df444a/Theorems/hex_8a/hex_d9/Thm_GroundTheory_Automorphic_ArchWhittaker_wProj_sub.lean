-- Prove2me | Theorems.hex_8a.hex_d9.Thm_GroundTheory_Automorphic_ArchWhittaker_wProj_sub
-- name    : GroundTheory.Automorphic.ArchWhittaker.wProj_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:28.6028+00:00
-- url     : https://prove2.me/theorems/8ad9fca1-a000-4ebb-b9b8-66c8d937ae81
-- title:
--   Arch Whittaker: w Proj sub
-- statement:
--   The Arch Whittaker construction uses the w Proj sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L126-L129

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

theorem GroundTheory.Automorphic.ArchWhittaker.wProj_sub (j : ℤ) (x y : H) : wProj σ j (x - y) = wProj σ j x - wProj σ j y := by sorry
