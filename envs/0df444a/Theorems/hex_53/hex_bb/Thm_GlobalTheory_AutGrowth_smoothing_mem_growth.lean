-- Prove2me | Theorems.hex_53.hex_bb.Thm_GlobalTheory_AutGrowth_smoothing_mem_growth
-- name    : GlobalTheory.AutGrowth.smoothing_mem_growth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:12:14.026801+00:00
-- url     : https://prove2.me/theorems/53bbb46e-988c-5d61-b488-cc3bd55d9c75
-- title:
--   Aut Growth: smoothing mem growth
-- statement:
--   The Aut Growth construction uses the smoothing mem growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLieSmoothingMemSlowlyIncreasing.lean#L37-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLieSmoothingMemSlowlyIncreasing.lean#L37-L99

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth

theorem GlobalTheory.AutGrowth.smoothing_mem_growth : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] (α : Lie E a → ℂ), IsTest (invSet E a) α →
    ∀ f ∈ growth E a, smoothing ν α f ∈ growth E a := by sorry
