-- Prove2me | Theorems.hex_c6.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_hw_pos
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_hw_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:46:49.561078+00:00
-- url     : https://prove2.me/theorems/c6ba9f61-915b-4381-89e8-6b7fbeb80490
-- title:
--   Trace Integrality: fock hw pos
-- statement:
--   The Trace Integrality construction uses the fock hw pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L305-L306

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_hw_pos {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) : 0 < (fockF (hw ℂ hn ν) (hw ℂ hn ν)).re := by sorry
