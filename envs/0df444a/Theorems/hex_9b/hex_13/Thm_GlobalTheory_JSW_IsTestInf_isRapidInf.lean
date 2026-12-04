-- Prove2me | Theorems.hex_9b.hex_13.Thm_GlobalTheory_JSW_IsTestInf_isRapidInf
-- name    : GlobalTheory.JSW.IsTestInf.isRapidInf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:34.999194+00:00
-- url     : https://prove2.me/theorems/9b135a92-a536-587e-aab7-85791acc0802
-- title:
--   Is Test Inf: is Rapid Inf
-- statement:
--   The Is Test Inf construction uses the is Rapid Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentation.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSmoothKernelRepresentation.lean#L49-L61

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothKernelRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical MeasureTheory NumberField Topology
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.IsTestInf.isRapidInf {f : Lie E a → ℂ} (hf : IsTestInf f) :
    IsRapidInf (volume : Measure (Lie E a)) f unitOrOne := by sorry
