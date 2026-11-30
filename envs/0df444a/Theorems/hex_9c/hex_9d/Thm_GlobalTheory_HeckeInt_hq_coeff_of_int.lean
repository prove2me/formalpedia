-- Prove2me | Theorems.hex_9c.hex_9d.Thm_GlobalTheory_HeckeInt_hq_coeff_of_int
-- name    : GlobalTheory.HeckeInt.hq_coeff_of_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:44.437049+00:00
-- url     : https://prove2.me/theorems/9c9d1a2d-3094-4910-8e2e-5c78d6a0bea5
-- title:
--   Hecke Int: hq coeff of int
-- statement:
--   The Hecke Int construction uses the hq coeff of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponents.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponents.lean#L87-L102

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

theorem GlobalTheory.HeckeInt.hq_coeff_of_int : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (q : ℕ), 0 < q → ∀ φ : HahnSeries ℚ Ω,
    (∀ r : ℚ, φ.coeff r ≠ 0 → r.den = 1) → ∀ s : ℚ,
      (hq ε q φ).coeff s = if s.den = 1 then φ.coeff ((q : ℚ) * s) else 0 := by sorry
