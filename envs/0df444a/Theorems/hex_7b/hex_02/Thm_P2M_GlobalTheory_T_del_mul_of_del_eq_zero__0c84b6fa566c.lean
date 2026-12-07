-- Prove2me | Theorems.hex_7b.hex_02.Thm_P2M_GlobalTheory_T_del_mul_of_del_eq_zero__0c84b6fa566c
-- name    : P2M_GlobalTheory_T_del_mul_of_del_eq_zero__0c84b6fa566c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:23:28.088901+00:00
-- url     : https://prove2.me/theorems/7b02c909-939b-506d-ba09-f9e2d2390af7
-- title:
--   P2 M Global Theory T del mul of del eq zero  0c84b6fa566c: P2 M Global Theory T del mul of del eq zero  0c84b6fa566c
-- statement:
--   The P2 M Global Theory T del mul of del eq zero  0c84b6fa566c construction uses the P2 M Global Theory T del mul of del eq zero  0c84b6fa566c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelMulOfDelEqZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelMulOfDelEqZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_53.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_del_mul_of_del_eq_zero__0c84b6fa566c : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α β : A.Fld), A.IsForm α → A.IsForm β → A.del β = 0 → A.del (α * β) = A.del α * β := by sorry

alias «GlobalTheory».«T».«del_mul_of_del_eq_zero'» := P2M_GlobalTheory_T_del_mul_of_del_eq_zero__0c84b6fa566c
