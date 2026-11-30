-- Prove2me | Theorems.hex_a5.hex_42.Thm_GlobalTheory_DualFormValues_coeff_eq_zero
-- name    : GlobalTheory.DualFormValues.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T12:52:07.641227+00:00
-- url     : https://prove2.me/theorems/a542367a-7cbd-4673-bdce-3df73360ff0f
-- title:
--   Dual Form Values: coeff eq zero
-- statement:
--   The Dual Form Values construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannClEqSum.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannClEqSum.lean#L18-L39

import Mathlib
import Definitions.hex_02.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTermOrigin
import Definitions.hex_53.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannClEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates GlobalTheory.DeformedSum
open GlobalTheory GlobalTheory.DualFormValues
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.DualFormValues.coeff_eq_zero (c : (E →+* ℂ) → (E →+* ℂ) → ℂ)
    (h : ∀ x y : E, ∑ τ₁, ∑ τ₂, c τ₁ τ₂ * (τ₁ x * τ₂ y) = 0) (τ₁ τ₂ : E →+* ℂ) : c τ₁ τ₂ = 0 := by sorry
