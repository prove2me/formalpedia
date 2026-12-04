-- Prove2me | Theorems.hex_62.hex_f1.Thm_GlobalTheory_JSW_MirSemi_locSpan_le_rspan
-- name    : GlobalTheory.JSW.MirSemi.locSpan_le_rspan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:34:38.628578+00:00
-- url     : https://prove2.me/theorems/62f1a73f-59e7-527f-9856-53153e9e0e3a
-- title:
--   Mir Semi: loc Span le rspan
-- statement:
--   The Mir Semi construction uses the loc Span le rspan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerInfMemLocSpan.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerInfMemLocSpan.lean#L40-L41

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

theorem GlobalTheory.JSW.MirSemi.locSpan_le_rspan {π : CuspSub E a} {φ : Sm E a} (hφ : φ ∈ π.V) : locSpan S φ.1 ≤ rspan π := by sorry
