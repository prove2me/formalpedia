-- Prove2me | Theorems.hex_4e.hex_9e.Thm_P2M_GlobalTheory_GamMul_Hom_dg_mul__531f04621465
-- name    : P2M_GlobalTheory_GamMul_Hom_dg_mul__531f04621465
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:11.812006+00:00
-- url     : https://prove2.me/theorems/4e9eebce-27b5-50e3-96e8-27c5a0f08c0c
-- title:
--   P2 M Global Theory Gam Mul Hom dg mul  531f04621465: P2 M Global Theory Gam Mul Hom dg mul  531f04621465
-- statement:
--   The P2 M Global Theory Gam Mul Hom dg mul  531f04621465 construction uses the P2 M Global Theory Gam Mul Hom dg mul  531f04621465 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L78-L81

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

theorem P2M_GlobalTheory_GamMul_Hom_dg_mul__531f04621465 (n o : ℕ) {p : ℕ} (hp : o + p ≤ n) (g g' : GL (Fin p) R) :
    dg n o (g * g') = dg n o g * dg n o g' := by sorry

alias «GlobalTheory».«GamMul».«Hom».«dg_mul'» := P2M_GlobalTheory_GamMul_Hom_dg_mul__531f04621465
