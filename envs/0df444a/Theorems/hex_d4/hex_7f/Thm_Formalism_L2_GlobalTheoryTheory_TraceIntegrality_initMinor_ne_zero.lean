-- Prove2me | Theorems.hex_d4.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_initMinor_ne_zero
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.initMinor_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:37.161021+00:00
-- url     : https://prove2.me/theorems/d47f6851-2e53-475e-90f6-88b0d30a61ad
-- title:
--   Trace Integrality: init Minor ne zero
-- statement:
--   The Trace Integrality construction uses the init Minor ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L150-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L150-L173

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.initMinor_ne_zero {r n s : ℕ} (I : Fin s → Fin r) (hI : Function.Injective I) (hs : s ≤ n) :
    initMinor ℂ (n := n) I hs ≠ 0 := by sorry
