-- Prove2me | Theorems.hex_96.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_trace_re_sum
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.trace_re_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:37.209911+00:00
-- url     : https://prove2.me/theorems/96d3777e-2325-5acc-a39e-b3bd402fc3b5
-- title:
--   Trace Integrality: trace re sum
-- statement:
--   The Trace Integrality construction uses the trace re sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ShortAtMeanLog.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ShortAtMeanLog.lean#L12-L42

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_e1.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ColumnParametrizationOffDiagonal
import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ShortAtMeanLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Formalism.HN

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.trace_re_sum (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (z : E) :
    ((Algebra.trace ℚ E z : ℚ) : ℝ) = ∑ w : InfinitePlace E, 2 * (w.embedding z).re := by sorry
