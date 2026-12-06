-- Prove2me | Theorems.hex_50.hex_11.Thm_GlobalTheory_eventually_le_of_poly_asymptotics
-- name    : GlobalTheory.eventually_le_of_poly_asymptotics
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:11:11.931292+00:00
-- url     : https://prove2.me/theorems/501170d4-c87c-51c7-94e5-339b2db6af4d
-- title:
--   Global Theory: eventually le of poly asymptotics
-- statement:
--   The Global Theory construction uses the eventually le of poly asymptotics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLeOfPolyAsymptotics.lean#L6-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLeOfPolyAsymptotics.lean#L6-L67

import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_d9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLeOfPolyAsymptotics
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
open GlobalTheory

theorem GlobalTheory.eventually_le_of_poly_asymptotics :
    ∀ (d b : ℕ) (f : ℝ → ℕ → ℝ) (g : ℕ → ℝ) (α β : ℝ), 0 < d → 0 < b →
      (∀ η, 0 ≤ η → Tendsto (fun j : ℕ => f η j / (j : ℝ) ^ d) atTop (𝓝 (α + β * η))) →
      (∀ η, 0 < η → ∀ᶠ j : ℕ in atTop, g j ≤ f η j) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        g ((b * n + 1) * m) ≤ f 0 (b * n * m) + ε * ((n : ℝ) * m) ^ d := by sorry
