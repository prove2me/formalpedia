-- Prove2me | Theorems.hex_69.hex_77.Thm_PositivityTheory_RgJS_SchurJacobiTrudiEvaluation_evalAt_hL
-- name    : PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.evalAt_hL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:33:56.071156+00:00
-- url     : https://prove2.me/theorems/6977e38b-3b6f-56a3-9abf-21f8faaeca6d
-- title:
--   Schur Jacobi Trudi Evaluation: eval At h L
-- statement:
--   The Schur Jacobi Trudi Evaluation construction uses the eval At h L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L29-L33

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

theorem PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.evalAt_hL (z : Fin m → ℂˣ) (p : ℕ) : evalAt z (hL m p) = hN p (fun i => (z i : ℂ)) := by sorry
