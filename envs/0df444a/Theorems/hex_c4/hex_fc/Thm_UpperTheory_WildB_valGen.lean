-- Prove2me | Theorems.hex_c4.hex_fc.Thm_UpperTheory_WildB_valGen
-- name    : UpperTheory.WildB.valGen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:22.6542+00:00
-- url     : https://prove2.me/theorems/c4fc40cf-e6b3-538b-b7c6-c59a902900b0
-- title:
--   Wild B: val Gen
-- statement:
--   The Wild B construction uses the val Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/ValGen.lean#L77-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/ValGen.lean#L77-L124

import Mathlib
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
import Definitions.hex_60.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_ValGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct NNReal

theorem UpperTheory.WildB.valGen :
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ), p.Prime → ∀ (d : 𝓞 E) (m : ℕ), d ∈ differentIdeal ℤ (𝓞 E) → ¬ p ∣ m → (∀ a ∈ differentIdeal ℤ (𝓞 E), d ∣ (m : 𝓞 E) * a) → ∀ (C : Type) [Field C] (v : Valuation C ℝ≥0), v (p : C) < 1 → ∀ φ : E →+* C, v (φ (d : E)) ^ Module.finrank ℚ E = v (p : C) ^ padicValNat p (discr E).natAbs := by sorry
