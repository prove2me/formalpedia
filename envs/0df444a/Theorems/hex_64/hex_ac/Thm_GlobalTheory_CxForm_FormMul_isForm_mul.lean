-- Prove2me | Theorems.hex_64.hex_ac.Thm_GlobalTheory_CxForm_FormMul_isForm_mul
-- name    : GlobalTheory.CxForm.FormMul.isForm_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:20:46.067018+00:00
-- url     : https://prove2.me/theorems/64ac0f3d-c52e-509b-a408-2d26850eefa0
-- title:
--   Form Mul: is Form mul
-- statement:
--   The Form Mul construction uses the is Form mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormMul.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormMul.lean#L14-L24

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.FormMul

theorem GlobalTheory.CxForm.FormMul.isForm_mul : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α β : A.Fld),
    A.IsForm α → A.IsForm β → A.IsForm (α * β) := by sorry
