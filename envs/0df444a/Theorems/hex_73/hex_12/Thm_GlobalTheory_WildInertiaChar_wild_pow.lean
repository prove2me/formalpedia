-- Prove2me | Theorems.hex_73.hex_12.Thm_GlobalTheory_WildInertiaChar_wild_pow
-- name    : GlobalTheory.WildInertiaChar.wild_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:14:58.212436+00:00
-- url     : https://prove2.me/theorems/7312633f-3f98-415e-aa6a-10c6224dea08
-- title:
--   Wild Inertia Char: wild pow
-- statement:
--   The Wild Inertia Char construction uses the wild pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedOfPowFixed.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedOfPowFixed.lean#L9-L28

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

theorem GlobalTheory.WildInertiaChar.wild_pow (A : ValuationSubring Ω) (σ : Ω ≃ₐ[E] Ω)
    (h : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) (i : ℕ) :
    ∀ y : Ω, y ≠ 0 → A.valuation ((σ ^ i) y / y - 1) < 1 := by sorry
