-- Prove2me | Theorems.hex_c6.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_family_of_adjoint
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_family_of_adjoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:42.302779+00:00
-- url     : https://prove2.me/theorems/c622d08a-6fd3-54dc-8b09-0d393bb8a12c
-- title:
--   Trace Integrality: branching family of adjoint
-- statement:
--   The Trace Integrality construction uses the branching family of adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L563-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L563-L563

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_family_of_adjoint (h : AdjointIntegrality) : Link3F := by sorry
