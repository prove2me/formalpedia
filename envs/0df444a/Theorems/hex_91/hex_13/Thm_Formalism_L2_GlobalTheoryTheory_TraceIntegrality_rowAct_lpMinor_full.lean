-- Prove2me | Theorems.hex_91.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_lpMinor_full
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_lpMinor_full
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:45:46.957539+00:00
-- url     : https://prove2.me/theorems/9113099b-4ef2-4577-a141-7895a1318c84
-- title:
--   Trace Integrality: row Act lp Minor full
-- statement:
--   The Trace Integrality construction uses the row Act lp Minor full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L102-L112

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_lpMinor_full (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rowAct ℂ A (lpMinor ℂ (r := n) (n := n) n le_rfl le_rfl) =
      C A.det * lpMinor ℂ (r := n) (n := n) n le_rfl le_rfl := by sorry
