-- Prove2me | Theorems.hex_a3.hex_b6.Thm_GlobalTheory_WildInertiaChar_fixed_of_pow_fixed
-- name    : GlobalTheory.WildInertiaChar.fixed_of_pow_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:03:08.781258+00:00
-- url     : https://prove2.me/theorems/a3b62b7c-c64c-520e-aee1-a11e27d6ff20
-- title:
--   Wild Inertia Char: fixed of pow fixed
-- statement:
--   The Wild Inertia Char construction uses the fixed of pow fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedOfPowFixed.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedOfPowFixed.lean#L30-L46

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.WildInertiaChar
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.WildInertiaChar.fixed_of_pow_fixed (A : ValuationSubring Ω) (τ : Ω ≃ₐ[E] Ω)
    (h : ∀ y : Ω, y ≠ 0 → A.valuation (τ y / y - 1) < 1) (k : ℕ)
    (hk : ¬ A.valuation (k : Ω) < 1) (x : Ω) (hx : (τ ^ k) x = x) : τ x = x := by sorry
