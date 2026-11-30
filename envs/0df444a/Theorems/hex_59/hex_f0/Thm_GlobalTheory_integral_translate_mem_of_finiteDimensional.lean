-- Prove2me | Theorems.hex_59.hex_f0.Thm_GlobalTheory_integral_translate_mem_of_finiteDimensional
-- name    : GlobalTheory.integral_translate_mem_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:29.208487+00:00
-- url     : https://prove2.me/theorems/59f0ad23-18af-5e17-bc44-afc4eb4deaad
-- title:
--   Global Theory: integral translate mem of finite Dimensional
-- statement:
--   The Global Theory construction uses the integral translate mem of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRep.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRep.lean#L19-L51

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.integral_translate_mem_of_finiteDimensional {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Q : Subgroup G) [CompactSpace Q] [MeasurableSpace Q]
    [OpensMeasurableSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ]
    (V : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ w ∈ V, ∀ q ∈ Q, (fun g => w (q * g)) ∈ V) (P : G → ℂ) (hP : P ∈ V)
    (hPc : Continuous P) (c : Q → ℂ) (hc : Continuous c) :
    (fun g => ∫ q, c q * P (((q⁻¹ : Q) : G) * g) ∂μ) ∈ V := by sorry
