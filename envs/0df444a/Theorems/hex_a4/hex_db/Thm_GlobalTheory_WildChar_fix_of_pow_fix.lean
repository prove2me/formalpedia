-- Prove2me | Theorems.hex_a4.hex_db.Thm_GlobalTheory_WildChar_fix_of_pow_fix
-- name    : GlobalTheory.WildChar.fix_of_pow_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:30:39.679399+00:00
-- url     : https://prove2.me/theorems/a4dbd10f-c491-51a6-a192-73b8506e851d
-- title:
--   Wild Char: fix of pow fix
-- statement:
--   The Wild Char construction uses the fix of pow fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterTrivialAtWildOfCoprimePow.lean#L61-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterTrivialAtWildOfCoprimePow.lean#L61-L86

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_bb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.WildChar

theorem GlobalTheory.WildChar.fix_of_pow_fix {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (p : ℕ)
    (A : ValuationSubring Ω) (hp : A.valuation (p : Ω) < 1)
    (τ : Gal(Ω/F)) (hτ : ∀ y : Ω, y ≠ 0 → A.valuation (τ y / y - 1) < 1)
    (n : ℕ) (hn : Nat.Coprime n p) (y : Ω) (hy : (τ ^ n) y = y) : τ y = y := by sorry
