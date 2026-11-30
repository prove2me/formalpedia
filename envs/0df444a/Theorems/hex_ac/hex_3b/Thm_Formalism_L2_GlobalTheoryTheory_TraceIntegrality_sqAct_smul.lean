-- Prove2me | Theorems.hex_ac.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sqAct_smul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.sqAct_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:37.179228+00:00
-- url     : https://prove2.me/theorems/ac3b94a4-3872-5b36-8372-f30876833b56
-- title:
--   Trace Integrality: sq Act smul
-- statement:
--   The Trace Integrality construction uses the sq Act smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L224-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L224-L227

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.sqAct_smul {N : ℕ} (lam : DomWeight N) (g : GL (Fin N) ℂ) (a : ℂ) (f : MvPolynomial (Fin N × Fin N) ℂ) :
    sqAct ℂ N lam g (a • f) = a • sqAct ℂ N lam g f := by sorry
