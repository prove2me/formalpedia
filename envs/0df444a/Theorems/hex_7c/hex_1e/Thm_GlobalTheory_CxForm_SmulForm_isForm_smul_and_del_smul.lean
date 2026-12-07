-- Prove2me | Theorems.hex_7c.hex_1e.Thm_GlobalTheory_CxForm_SmulForm_isForm_smul_and_del_smul
-- name    : GlobalTheory.CxForm.SmulForm.isForm_smul_and_del_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:19:05.994081+00:00
-- url     : https://prove2.me/theorems/7c1eec1f-0dcc-5e83-a2af-fb8810508705
-- title:
--   Smul Form: is Form smul and del smul
-- statement:
--   The Smul Form construction uses the is Form smul and del smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormSmulDelSmul.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormSmulDelSmul.lean#L17-L35

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormSmulDelSmul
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
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.SmulForm

theorem GlobalTheory.CxForm.SmulForm.isForm_smul_and_del_smul {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (c : ℂ)
    (α : A.Fld) (h : A.IsForm α) : A.IsForm (c • α) ∧ A.del (c • α) = c • A.del α := by sorry
