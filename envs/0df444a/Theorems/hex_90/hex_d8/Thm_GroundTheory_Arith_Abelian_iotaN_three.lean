-- Prove2me | Theorems.hex_90.hex_d8.Thm_GroundTheory_Arith_Abelian_iotaN_three
-- name    : GroundTheory.Arith.Abelian.iotaN_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:22.84517+00:00
-- url     : https://prove2.me/theorems/90d8deaa-7d35-59eb-9df9-df02cfef6837
-- title:
--   Abelian: iota N three
-- statement:
--   The Abelian construction uses the iota N three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L196-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L196-L290

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing

theorem GroundTheory.Arith.Abelian.iotaN_three {n : ℕ} {N a₁ b₁ m₁ a₂ b₂ m₂ a₃ b₃ m₃ : ℕ∞} (hN : 1 ≤ N)
    (c₁ : (a₁ < b₁ ∧ a₁ = N ∧ m₁ = N) ∨ (b₁ ≤ a₁ ∧ b₁ = min m₁ N))
    (c₂ : (a₂ < b₂ ∧ a₂ = N ∧ m₂ = N) ∨ (b₂ ≤ a₂ ∧ b₂ = min m₂ N))
    (c₃ : (a₃ < b₃ ∧ a₃ = N ∧ m₃ = N) ∨ (b₃ ≤ a₃ ∧ b₃ = min m₃ N))
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃)
    (s₁ : a₁ < b₁ → (n : ℕ∞) < 3 * N → a₁ + b₁ = n)
    (s₂ : a₂ < b₂ → (n : ℕ∞) < 3 * N → a₂ + b₂ = n)
    (s₃ : a₃ < b₃ → (n : ℕ∞) < 3 * N → a₃ + b₃ = n)
    (hsm : 2 * N < n → m₁ + m₂ + m₃ = 2 * N)
    (hsb : (3 * N < n → b₁ + b₂ + b₃ = 3 * N) ∧ ((n : ℕ∞) < 3 * N → b₁ + b₂ + b₃ = n) ∧
      (3 * N = n → (n : ℕ∞) ≤ b₁ + b₂ + b₃)) :
    iotaN n a₁ b₁ + iotaN n a₂ b₂ + iotaN n a₃ b₃ = 0 := by sorry
