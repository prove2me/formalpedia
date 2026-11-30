-- Prove2me | Theorems.hex_bd.hex_52.Thm_GlobalTheory_TameInertiaGen_tameChar_eq_one
-- name    : GlobalTheory.TameInertiaGen.tameChar_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:12:53.115347+00:00
-- url     : https://prove2.me/theorems/bd5260c8-b29f-5515-998d-6cdf69916a45
-- title:
--   Tame Inertia Gen: tame Char eq one
-- statement:
--   The Tame Inertia Gen construction uses the tame Char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L181-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L181-L183

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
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
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.TameInertiaGen.tameChar_eq_one {A : ValuationSubring Ω} {r : Ωˣ} {N p : ℕ} (hN : N ≠ 0) (hr : (r : Ω) ^ N = p)
    (σ : Ine (F := E) A) : tameChar A hN hr σ = 1 ↔ cob σ.1 r ∈ A.principalUnitGroup := by sorry
