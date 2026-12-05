-- Prove2me | Theorems.hex_99.hex_ec.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_of_adjoint
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_of_adjoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:41.893372+00:00
-- url     : https://prove2.me/theorems/99ecd3f8-740d-55e3-9ef0-e6635a21eda5
-- title:
--   Trace Integrality: branching link of adjoint
-- statement:
--   The Trace Integrality construction uses the branching link of adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L561-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L561-L561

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_of_adjoint (h : AdjointIntegrality) : Link3 := by sorry
