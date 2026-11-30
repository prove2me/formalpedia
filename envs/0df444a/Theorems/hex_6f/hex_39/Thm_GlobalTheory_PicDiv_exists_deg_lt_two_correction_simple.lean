-- Prove2me | Theorems.hex_6f.hex_39.Thm_GlobalTheory_PicDiv_exists_deg_lt_two_correction_simple
-- name    : GlobalTheory.PicDiv.exists_deg_lt_two_correction_simple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:44.667798+00:00
-- url     : https://prove2.me/theorems/6f39ab36-ca43-4bf2-aa7e-22f21beafd4c
-- title:
--   Pic Div: exists deg lt two correction simple
-- statement:
--   The Pic Div construction uses the exists deg lt two correction simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegLtTwoCorrectionSimple.lean#L8-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegLtTwoCorrectionSimple.lean#L8-L61

import Mathlib
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_1e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegLtTwoCorrectionSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv

theorem GlobalTheory.PicDiv.exists_deg_lt_two_correction_simple :
    ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A]
      [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A]
      [Module.Free k[X] A] (n : ℕ) (b : Module.Basis (Fin n) k[X] A) (P₀ : Ideal A) (w : A),
      P₀.IsMaximal → ∃ p : Fin n → k[X], (∀ i, (p i).degree < (2 : ℕ)) ∧
        w + ∑ i, p i • b i ∈ P₀ ∧ w + ∑ i, p i • b i ∉ P₀ ^ 2 := by sorry
