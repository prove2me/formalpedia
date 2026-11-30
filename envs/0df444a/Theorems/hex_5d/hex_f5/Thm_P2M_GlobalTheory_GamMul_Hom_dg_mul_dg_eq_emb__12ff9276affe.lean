-- Prove2me | Theorems.hex_5d.hex_f5.Thm_P2M_GlobalTheory_GamMul_Hom_dg_mul_dg_eq_emb__12ff9276affe
-- name    : P2M_GlobalTheory_GamMul_Hom_dg_mul_dg_eq_emb__12ff9276affe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:11.615338+00:00
-- url     : https://prove2.me/theorems/5df5bb85-8eb6-5054-8f12-04f8cd7c3c3f
-- title:
--   P2 M Global Theory Gam Mul Hom dg mul dg eq emb  12ff9276affe: P2 M Global Theory Gam Mul Hom dg mul dg eq emb  12ff9276affe
-- statement:
--   The P2 M Global Theory Gam Mul Hom dg mul dg eq emb  12ff9276affe construction uses the P2 M Global Theory Gam Mul Hom dg mul dg eq emb  12ff9276affe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L144-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L144-L187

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

theorem P2M_GlobalTheory_GamMul_Hom_dg_mul_dg_eq_emb__12ff9276affe (n p q : ℕ) (h : p + q = n) (a : GL (Fin p) R) (b : GL (Fin q) R) :
    dg n 0 a * dg n p b = emb₂ R (stdSum h) (a, b) := by sorry

alias «GlobalTheory».«GamMul».«Hom».«dg_mul_dg_eq_emb₂» := P2M_GlobalTheory_GamMul_Hom_dg_mul_dg_eq_emb__12ff9276affe
