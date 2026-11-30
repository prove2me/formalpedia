-- Prove2me | Theorems.hex_b6.hex_45.Thm_P2M_GlobalTheory_GamMul_PutNest_put_apply__ead6b2a1ff65
-- name    : P2M_GlobalTheory_GamMul_PutNest_put_apply__ead6b2a1ff65
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:47:42.655665+00:00
-- url     : https://prove2.me/theorems/b645ea24-3815-5b43-851d-4cb94cecd69a
-- title:
--   P2 M Global Theory Gam Mul Put Nest put apply  ead6b2a1ff65: P2 M Global Theory Gam Mul Put Nest put apply  ead6b2a1ff65
-- statement:
--   The P2 M Global Theory Gam Mul Put Nest put apply  ead6b2a1ff65 construction uses the P2 M Global Theory Gam Mul Put Nest put apply  ead6b2a1ff65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L7-L9

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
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
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.PutNest

theorem P2M_GlobalTheory_GamMul_PutNest_put_apply__ead6b2a1ff65 {R : Type} [CommRing R] (n o₁ o₂ : ℕ) {p q : ℕ} (X : Matrix (Fin p) (Fin q) R) (i j : Fin n) :
    put n o₁ o₂ X i j = if h : (o₁ ≤ i.val ∧ i.val < o₁ + p) ∧ (o₂ ≤ j.val ∧ j.val < o₂ + q) then
      X ⟨i.val - o₁, by omega⟩ ⟨j.val - o₂, by omega⟩ else 0 := by sorry

alias «GlobalTheory».«GamMul».«PutNest».«put_apply'» := P2M_GlobalTheory_GamMul_PutNest_put_apply__ead6b2a1ff65
