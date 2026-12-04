-- Prove2me | Theorems.hex_b2.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockN_ext_cNu
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockN_ext_cNu
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:00:13.333165+00:00
-- url     : https://prove2.me/theorems/b29c821d-60b6-543d-a40e-34837f892b5c
-- title:
--   Trace Integrality: fock N ext c Nu
-- statement:
--   The Trace Integrality construction uses the fock N ext c Nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean#L26-L31

import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_bf.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockNExtCNu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockN_ext_cNu (lam : DomWeight n) :
    fockN (extremal ℂ n lam) = cNu lam.natW * ∏ s, ((lam.natW s).factorial : ℝ) := by sorry
