-- Prove2me | Theorems.hex_bd.hex_34.Thm_GlobalTheory_PrinTwo_Dilation_indicator_sub_ind_mem
-- name    : GlobalTheory.PrinTwo.Dilation.indicator_sub_ind_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:59:59.490178+00:00
-- url     : https://prove2.me/theorems/bd34c5d1-f6b9-45db-b3e0-89a52ba0dfee
-- title:
--   Dilation: indicator sub ind mem
-- statement:
--   The Dilation construction uses the indicator sub ind mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L134-L135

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

theorem GlobalTheory.PrinTwo.Dilation.indicator_sub_ind_mem (c : k) (s : kˣ) : (ball c s).indicator (1 : k → ℂ) - ind s ∈ elemSpan k := by sorry
