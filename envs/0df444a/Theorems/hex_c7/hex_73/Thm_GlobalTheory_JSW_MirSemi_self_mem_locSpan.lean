-- Prove2me | Theorems.hex_c7.hex_73.Thm_GlobalTheory_JSW_MirSemi_self_mem_locSpan
-- name    : GlobalTheory.JSW.MirSemi.self_mem_locSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:34:22.837172+00:00
-- url     : https://prove2.me/theorems/c7739798-8122-5951-90e4-ba2ab16d8de2
-- title:
--   Mir Semi: self mem loc Span
-- statement:
--   The Mir Semi construction uses the self mem loc Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerInfMemLocSpan.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerInfMemLocSpan.lean#L22-L23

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

theorem GlobalTheory.JSW.MirSemi.self_mem_locSpan : F₀ ∈ locSpan S F₀ := by sorry
