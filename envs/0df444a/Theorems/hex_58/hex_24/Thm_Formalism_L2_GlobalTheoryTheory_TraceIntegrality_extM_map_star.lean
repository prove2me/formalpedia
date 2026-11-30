-- Prove2me | Theorems.hex_58.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_extM_map_star
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.extM_map_star
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:39:17.442127+00:00
-- url     : https://prove2.me/theorems/582407bd-489c-4df8-ab80-aeda6db0ebfc
-- title:
--   Trace Integrality: ext M map star
-- statement:
--   The Trace Integrality construction uses the ext M map star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L206-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L206-L210

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.extM_map_star {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    (Formalism.BranchingDeterminantCap.extM ℂ g).map star = Formalism.BranchingDeterminantCap.extM ℂ (g.map star) := by sorry
