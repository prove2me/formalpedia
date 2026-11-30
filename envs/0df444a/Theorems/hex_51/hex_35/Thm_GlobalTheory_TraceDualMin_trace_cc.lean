-- Prove2me | Theorems.hex_51.hex_35.Thm_GlobalTheory_TraceDualMin_trace_cc
-- name    : GlobalTheory.TraceDualMin.trace_cc
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:10:42.995044+00:00
-- url     : https://prove2.me/theorems/51359270-2f9a-491b-a3b8-0dc144a90d7d
-- title:
--   Trace Dual Min: trace cc
-- statement:
--   The Trace Dual Min construction uses the trace cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/EmbeddingHermSelf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/EmbeddingHermSelf.lean#L31-L32

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_b0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingHermSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped nonZeroDivisors
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.TraceDualMin

theorem GlobalTheory.TraceDualMin.trace_cc (a : E) : Algebra.trace ℚ E (cc a) = Algebra.trace ℚ E a := by sorry
