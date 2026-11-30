-- Prove2me | Theorems.hex_a5.hex_57.Thm_GlobalTheory_GamMul_Hom_put_entry
-- name    : GlobalTheory.GamMul.Hom.put_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:06.023607+00:00
-- url     : https://prove2.me/theorems/a557348b-3d1b-5ac5-a7c4-84c0c6e1ff15
-- title:
--   Hom: put entry
-- statement:
--   The Hom construction uses the put entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L12-L15

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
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
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Hom
variable {R : Type} [CommRing R]

theorem GlobalTheory.GamMul.Hom.put_entry (n o₁ o₂ : ℕ) {p q : ℕ} (X : Matrix (Fin p) (Fin q) R) (i j : Fin n) :
    put n o₁ o₂ X i j =
      if h : (o₁ ≤ i.val ∧ i.val < o₁ + p) ∧ (o₂ ≤ j.val ∧ j.val < o₂ + q) then
        X ⟨i.val - o₁, by omega⟩ ⟨j.val - o₂, by omega⟩ else 0 := by sorry
