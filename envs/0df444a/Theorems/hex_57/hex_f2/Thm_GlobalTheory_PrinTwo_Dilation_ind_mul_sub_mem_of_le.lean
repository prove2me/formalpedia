-- Prove2me | Theorems.hex_57.hex_f2.Thm_GlobalTheory_PrinTwo_Dilation_ind_mul_sub_mem_of_le
-- name    : GlobalTheory.PrinTwo.Dilation.ind_mul_sub_mem_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:33.221889+00:00
-- url     : https://prove2.me/theorems/57f26008-ab4a-42bb-bac1-316ee2ffd5da
-- title:
--   Dilation: ind mul sub mem of le
-- statement:
--   The Dilation construction uses the ind mul sub mem of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L137-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L137-L164

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Dilation.ind_mul_sub_mem_of_le {b : kˣ} (hb : valuation k (b : k) ≤ 1) (t : kˣ) :
    ind (b * t) - ((nabs k b : ℝ) : ℂ) • ind t ∈ elemSpan k := by sorry
