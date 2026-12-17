-- Prove2me | Theorems.hex_7d.hex_a7.Thm_UpperTheory_WildB_normGen
-- name    : UpperTheory.WildB.normGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:09.000046+00:00
-- url     : https://prove2.me/theorems/7da7cb32-5b8b-5db3-a216-4abdd187c028
-- title:
--   Wild B: norm Gen
-- statement:
--   The Wild B construction uses the norm Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/NormGen.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/NormGen.lean#L7-L25

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_60.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_ValGen
import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_NormGen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped NNReal

theorem UpperTheory.WildB.normGen :
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ) [Fact p.Prime] (d : 𝓞 E) (m : ℕ), d ∈ differentIdeal ℤ (𝓞 E) → ¬ p ∣ m → (∀ a ∈ differentIdeal ℤ (𝓞 E), d ∣ (m : 𝓞 E) * a) → ∀ φ : E →+* ℂ_[p], Real.log ‖φ (d : E)‖ = -(GlobalTheory.ShFam.Pad.vDiff E p * Real.log p) := by sorry
