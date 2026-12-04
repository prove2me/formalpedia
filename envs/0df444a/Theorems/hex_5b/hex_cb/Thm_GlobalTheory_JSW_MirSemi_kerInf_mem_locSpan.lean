-- Prove2me | Theorems.hex_5b.hex_cb.Thm_GlobalTheory_JSW_MirSemi_kerInf_mem_locSpan
-- name    : GlobalTheory.JSW.MirSemi.kerInf_mem_locSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:34:25.704514+00:00
-- url     : https://prove2.me/theorems/5bcb3270-1320-5878-af17-24b183cef4e9
-- title:
--   Mir Semi: ker Inf mem loc Span
-- statement:
--   The Mir Semi construction uses the ker Inf mem loc Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerInfMemLocSpan.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerInfMemLocSpan.lean#L29-L32

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 E))} {F₀ : GA E a → ℂ}

theorem GlobalTheory.JSW.MirSemi.kerInf_mem_locSpan {F : GA E a → ℂ} (hF : F ∈ locSpan S F₀) {X : Type} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {k : X → ℂ} {γ : X → GL (Fin a) (Cinf E)} (hk : IsRapidInf ν k γ) :
    kerInf ν k γ F ∈ locSpan S F₀ := by sorry
