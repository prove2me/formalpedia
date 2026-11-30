-- Prove2me | Theorems.hex_bf.hex_5f.Thm_GlobalTheory_KZ_BettiB_eq_zero_of_btZ_zero
-- name    : GlobalTheory.KZ.BettiB.eq_zero_of_btZ_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:57:51.672684+00:00
-- url     : https://prove2.me/theorems/bf5f9669-a0ae-49a4-b334-8c1cf37f540e
-- title:
--   Betti B: eq zero of bt Z zero
-- statement:
--   The Betti B construction uses the eq zero of bt Z zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfBettiKummerRelationPadicZero.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfBettiKummerRelationPadicZero.lean#L36-L59

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_51.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRootMem
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfBettiKummerRelationPadicZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB

theorem GlobalTheory.KZ.BettiB.eq_zero_of_btZ_zero : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l : ℕ) [Fact l.Prime], 0 < N → ∀ b : X.Fn l, BtZ X N l b 0 → b = 0 := by sorry
