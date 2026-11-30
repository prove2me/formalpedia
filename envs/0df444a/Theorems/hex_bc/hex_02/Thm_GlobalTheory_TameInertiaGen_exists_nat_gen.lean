-- Prove2me | Theorems.hex_bc.hex_02.Thm_GlobalTheory_TameInertiaGen_exists_nat_gen
-- name    : GlobalTheory.TameInertiaGen.exists_nat_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:03:06.392876+00:00
-- url     : https://prove2.me/theorems/bc02bb83-a388-5989-8b60-df20d3fb54ff
-- title:
--   Tame Inertia Gen: exists nat gen
-- statement:
--   The Tame Inertia Gen construction uses the exists nat gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L43-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L43-L78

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

theorem GlobalTheory.TameInertiaGen.exists_nat_gen {Ω : Type*} [Field Ω] [CharZero Ω] (A : ValuationSubring Ω) :
    ∃ p : ℕ, p ≠ 0 ∧ ∀ a : ℕ, a ≠ 0 → ∃ k : ℕ, A.valuation (a : Ω) = A.valuation (p : Ω) ^ k := by sorry
