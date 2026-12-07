-- Prove2me | Theorems.hex_52.hex_82.Thm_GlobalTheory_CxForm_DelClosed_del_mul_of_del_eq_zero
-- name    : GlobalTheory.CxForm.DelClosed.del_mul_of_del_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:20:46.651077+00:00
-- url     : https://prove2.me/theorems/528219ab-9a66-5760-aa29-8ded1bc91818
-- title:
--   Del Closed: del mul of del eq zero
-- statement:
--   The Del Closed construction uses the del mul of del eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelMulOfDelEqZero.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelMulOfDelEqZero.lean#L12-L21

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZero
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelClosed

theorem GlobalTheory.CxForm.DelClosed.del_mul_of_del_eq_zero : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n)
    (α β : A.Fld), A.IsForm α → A.IsForm β → A.del β = 0 → A.del (α * β) = A.del α * β := by sorry
