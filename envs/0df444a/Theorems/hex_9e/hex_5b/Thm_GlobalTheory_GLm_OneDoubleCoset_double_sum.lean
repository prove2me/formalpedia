-- Prove2me | Theorems.hex_9e.hex_5b.Thm_GlobalTheory_GLm_OneDoubleCoset_double_sum
-- name    : GlobalTheory.GLm.OneDoubleCoset.double_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:43:12.365173+00:00
-- url     : https://prove2.me/theorems/9e5b7a9e-dff9-540c-9252-385388ea4392
-- title:
--   One Double Coset: double sum
-- statement:
--   The One Double Coset construction uses the double sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L64-L79

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OneDoubleCoset
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.GLm.OneDoubleCoset.double_sum (H₁ H₂ : Subgroup G) (l₁ : H₁ →* ℂˣ) (l₂ : H₂ →* ℂˣ)
    (hag : ∀ (a : H₁) (b : H₂), (a : G) = b → l₁ a = l₂ b)
    (hM : ∀ h ∈ H₂, h ∉ H₁ → ∃ a a' : H₁, (a' : G) = h⁻¹ * a * h ∧ l₁ a' ≠ l₁ a)
    {φ : G → ℂ} (hφ : IsClass φ) :
    ∑ b : H₂, ∑ a : H₁, (((l₂ b)⁻¹ : ℂˣ) : ℂ) * ((((l₁ a)⁻¹ : ℂˣ) : ℂ) * φ (a * b)) =
      ((Finset.univ.filter fun g : G => g ∈ H₁ ∧ g ∈ H₂).card : ℂ) *
        ∑ a : H₁, (((l₁ a)⁻¹ : ℂˣ) : ℂ) * φ a := by sorry
