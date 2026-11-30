-- Prove2me | Theorems.hex_98.hex_0c.Thm_GlobalTheory_TameInertiaGen_exists_pow_eq
-- name    : GlobalTheory.TameInertiaGen.exists_pow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:03:16.569842+00:00
-- url     : https://prove2.me/theorems/980c1584-0f17-5dae-8c31-95a207e3827e
-- title:
--   Tame Inertia Gen: exists pow eq
-- statement:
--   The Tame Inertia Gen construction uses the exists pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L80-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L80-L131

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen

theorem GlobalTheory.TameInertiaGen.exists_pow_eq {Ω : Type*} [Field Ω] [CharZero Ω] (A : ValuationSubring Ω) {p : ℕ} (hp0 : p ≠ 0)
    (hp : ∀ a : ℕ, a ≠ 0 → ∃ k : ℕ, A.valuation (a : Ω) = A.valuation (p : Ω) ^ k)
    {y : Ω} (hy0 : y ≠ 0) (hy : IsAlgebraic ℤ y) :
    ∃ (m : ℕ) (k : ℤ), m ≠ 0 ∧ A.valuation y ^ m = A.valuation (p : Ω) ^ k := by sorry
