-- Prove2me | Theorems.hex_cd.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_weylProd_eq_dimV
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.weylProd_eq_dimV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:37.505306+00:00
-- url     : https://prove2.me/theorems/cde463ef-0230-527e-ad58-290561f81929
-- title:
--   Trace Integrality: weyl Prod eq dim V
-- statement:
--   The Trace Integrality construction uses the weyl Prod eq dim V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L195-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L195-L204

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.weylProd_eq_dimV {N : ℕ} (nu : Fin (N + 1) → ℤ) : Formalism.BranchingDeterminantCap.weylProd nu = dimV nu := by sorry
