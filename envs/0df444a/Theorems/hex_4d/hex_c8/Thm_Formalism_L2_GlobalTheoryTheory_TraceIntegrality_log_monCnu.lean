-- Prove2me | Theorems.hex_4d.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_log_monCnu
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.log_monCnu
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:39.22069+00:00
-- url     : https://prove2.me/theorems/4dc8d662-4dba-52e8-91cd-9b07e011e944
-- title:
--   Trace Integrality: log mon Cnu
-- statement:
--   The Trace Integrality construction uses the log mon Cnu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean#L119-L127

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.log_monCnu (lam : ι → DomWeight n) (hn : 0 < n) :
    -Real.log (monCnu lam) = ∑ τ, ((dW (lam τ) : ℝ) * Real.log n + Real.log (cNu (lam τ).natW)) := by sorry
