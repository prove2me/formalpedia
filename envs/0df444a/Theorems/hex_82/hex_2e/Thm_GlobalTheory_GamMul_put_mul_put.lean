-- Prove2me | Theorems.hex_82.hex_2e.Thm_GlobalTheory_GamMul_put_mul_put
-- name    : GlobalTheory.GamMul.put_mul_put
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:47.731944+00:00
-- url     : https://prove2.me/theorems/822ee752-8a95-540f-b1eb-5209dc6cad30
-- title:
--   Gam Mul: put mul put
-- statement:
--   The Gam Mul construction uses the put mul put property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PutMulPut.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PutMulPut.lean#L12-L51

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul

theorem GlobalTheory.GamMul.put_mul_put :
    ∀ (R : Type) [CommRing R] (n o₁ o₂ o₃ o₄ p q s t : ℕ) (X : Matrix (Fin p) (Fin q) R)
      (Y : Matrix (Fin q) (Fin s) R) (Z : Matrix (Fin t) (Fin s) R),
      (o₂ + q ≤ n → put n o₁ o₂ X * put n o₂ o₃ Y = put n o₁ o₃ (X * Y)) ∧
      ((o₂ + q ≤ o₃ ∨ o₃ + t ≤ o₂) → put n o₁ o₂ X * put n o₃ o₄ Z = 0) := by sorry
