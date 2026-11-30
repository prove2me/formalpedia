-- Prove2me | Theorems.hex_96.hex_7a.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_wProj_ne_zero
-- name    : GroundTheory.Automorphic.ArchWhittaker.exists_wProj_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:51:04.072085+00:00
-- url     : https://prove2.me/theorems/967a490b-840b-5b7e-b8a5-6977b9fd33bf
-- title:
--   Arch Whittaker: exists w Proj ne zero
-- statement:
--   The Arch Whittaker construction uses the exists w Proj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L255-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L255-L309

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

theorem GroundTheory.Automorphic.ArchWhittaker.exists_wProj_ne_zero {x : H} (hx : x ≠ 0) : ∃ j : ℤ, wProj σ j x ≠ 0 := by sorry
