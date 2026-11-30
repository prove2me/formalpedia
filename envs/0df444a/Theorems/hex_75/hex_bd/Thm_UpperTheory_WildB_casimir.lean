-- Prove2me | Theorems.hex_75.hex_bd.Thm_UpperTheory_WildB_casimir
-- name    : UpperTheory.WildB.casimir
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:32.64669+00:00
-- url     : https://prove2.me/theorems/75bd0004-1527-4d23-aeae-4a8876333ac1
-- title:
--   Wild B: casimir
-- statement:
--   The Wild B construction uses the casimir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/Casimir.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/Casimir.lean#L9-L38

import Mathlib
import Definitions.hex_d0.hex_30.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_TraceForm
import Definitions.hex_2c.hex_88.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_DualFamily
import Definitions.hex_e5.hex_d1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_EmbSum
import Definitions.hex_26.hex_e3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_Casimir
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
open Classical

theorem UpperTheory.WildB.casimir :
    ∀ (E : Type) [Field E] [NumberField E] (d : 𝓞 E) (m : ℕ), d ∈ differentIdeal ℤ (𝓞 E) → d ≠ 0 → (∀ a ∈ differentIdeal ℤ (𝓞 E), d ∣ (m : 𝓞 E) * a) → ∃ (n : ℕ) (a b : Fin n → 𝓞 E) (lam : 𝓞 E →+ ℤ), (∀ x : 𝓞 E, ∑ j, lam (b j * x) • a j = (m : 𝓞 E) * x) ∧ (∀ x : 𝓞 E, ∃ M : Fin n → Fin n → ℤ, (∀ j, x * a j = ∑ i, M i j • a i) ∧ ∀ i, x * b i = ∑ j, M i j • b j) ∧ ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (φ ψ : E →+* C), ∑ j, φ (a j : E) * ψ (b j : E) = if ψ = φ then φ (d : E) else 0 := by sorry
