-- Prove2me | Theorems.hex_5e.hex_11.Thm_GlobalTheory_HeckeInt_sum_eOm
-- name    : GlobalTheory.HeckeInt.sum_eOm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:14.697375+00:00
-- url     : https://prove2.me/theorems/5e11a497-e8b6-46e0-929c-73abd1a4fc43
-- title:
--   Hecke Int: sum e Om
-- statement:
--   The Hecke Int construction uses the sum e Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponents.lean#L50-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponents.lean#L50-L85

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_f1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumAtCuspHahnCoeffOfIntegralExponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.HeckeInt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.HeckeInt.sum_eOm [IsAlgClosed Ω] (ε : Ω →+* ℂ) (q : ℕ) (hq : 0 < q) (s : ℚ) (hs : ((q : ℚ) * s).den = 1) :
    ∑ j ∈ Finset.range q, eOm ε (s * (j : ℚ)) = if s.den = 1 then (q : Ω) else 0 := by sorry
