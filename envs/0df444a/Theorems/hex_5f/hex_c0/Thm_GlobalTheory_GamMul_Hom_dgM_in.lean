-- Prove2me | Theorems.hex_5f.hex_c0.Thm_GlobalTheory_GamMul_Hom_dgM_in
-- name    : GlobalTheory.GamMul.Hom.dgM_in
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:00.294818+00:00
-- url     : https://prove2.me/theorems/5fc05459-3ebf-5e25-b12f-23b5f1699a46
-- title:
--   Hom: dg M in
-- statement:
--   The Hom construction uses the dg M in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L89-L99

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

theorem GlobalTheory.GamMul.Hom.dgM_in (n o p : ℕ) (A : Matrix (Fin p) (Fin p) R) (i j : Fin n) (hi : o ≤ i.val ∧ i.val < o + p)
    (hj : o ≤ j.val ∧ j.val < o + p) :
    (1 - eye R n o o p + put n o o A) i j = A ⟨i.val - o, by omega⟩ ⟨j.val - o, by omega⟩ := by sorry
