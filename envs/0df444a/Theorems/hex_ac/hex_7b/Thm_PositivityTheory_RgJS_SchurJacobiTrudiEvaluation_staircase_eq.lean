-- Prove2me | Theorems.hex_ac.hex_7b.Thm_PositivityTheory_RgJS_SchurJacobiTrudiEvaluation_staircase_eq
-- name    : PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.staircase_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:33:55.668156+00:00
-- url     : https://prove2.me/theorems/ac7bd46a-c252-5690-bcae-cd5c9b85f3db
-- title:
--   Schur Jacobi Trudi Evaluation: staircase eq
-- statement:
--   The Schur Jacobi Trudi Evaluation construction uses the staircase eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L60-L64

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_b8.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_AlternantEvaluation_SchurJacobiTrudiOfAlternating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical AddMonoidAlgebra
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.SchurJacobiTrudiEvaluation
variable {m : ℕ}

theorem PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.staircase_eq : staircase m = fun i => ((stair m i : ℕ) : ℤ) := by sorry
