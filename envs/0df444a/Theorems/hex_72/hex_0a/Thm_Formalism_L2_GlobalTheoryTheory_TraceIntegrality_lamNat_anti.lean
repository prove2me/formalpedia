-- Prove2me | Theorems.hex_72.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lamNat_anti
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lamNat_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:17.516207+00:00
-- url     : https://prove2.me/theorems/720a86a4-bc5a-5265-842e-01c977fb3e29
-- title:
--   Trace Integrality: lam Nat anti
-- statement:
--   The Trace Integrality construction uses the lam Nat anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingIntegralNormalised.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingIntegralNormalised.lean#L15-L16

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lamNat_anti {n : ℕ} (lt : DomWeight (n + 1)) : Antitone (lamNat lt) := by sorry
