-- Prove2me | Theorems.hex_53.hex_dd.Thm_GlobalTheory_FibreLinear_integral_mem
-- name    : GlobalTheory.FibreLinear.integral_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:50.885842+00:00
-- url     : https://prove2.me/theorems/53dd9dd2-8458-41fc-b2f4-7770ab5fe381
-- title:
--   Fibre Linear: integral mem
-- statement:
--   The Fibre Linear construction uses the integral mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L115-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L115-L128

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreLinear
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] GlobalTheory.FibreLinear.t2Space_of_isNonarchimedeanLocalField'

theorem GlobalTheory.FibreLinear.integral_mem {ρ e d : ℕ}
    [MeasurableSpace (Matrix (Fin e) (Fin d) k)] [BorelSpace (Matrix (Fin e) (Fin d) k)]
    (μ : Measure (Matrix (Fin e) (Fin d) k)) [μ.IsAddHaarMeasure]
    (Θ : fullRk k (ρ + e) d) :
    (fun Y₁ : Matrix (Fin ρ) (Fin d) k => ∫ Y₂, Θ.1 (stack (Y₁, Y₂)) ∂μ) ∈ fullRk k ρ d := by sorry
