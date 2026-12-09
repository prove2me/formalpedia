-- Prove2me | Theorems.hex_cb.hex_b7.Thm_GlobalTheory_AutGrowth_smoothing_rt_Kinf
-- name    : GlobalTheory.AutGrowth.smoothing_rt_Kinf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:45:51.401798+00:00
-- url     : https://prove2.me/theorems/cbb73e06-3480-57dc-8fa0-06465b5f462c
-- title:
--   Aut Growth: smoothing rt Kinf
-- statement:
--   The Aut Growth construction uses the smoothing rt Kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothingRightTranslateMaxCompact.lean#L95-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothingRightTranslateMaxCompact.lean#L95-L108

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_39.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfSumSqLtOne
import Definitions.hex_ed.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingRightTranslateMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.AutGrowth.smoothing_rt_Kinf (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ν : Measure (Lie E a))
    [ν.IsAddHaarMeasure] (α : Lie E a → ℂ) (hα : KInv α) (ψ : GA E a → ℂ) (k : Kinf E a) (g : GA E a) :
    smoothing ν α (fun x => ψ (x * infGL E a (Unitary.toUnits k))) g = smoothing ν α ψ (g * infGL E a (Unitary.toUnits k)) := by sorry
