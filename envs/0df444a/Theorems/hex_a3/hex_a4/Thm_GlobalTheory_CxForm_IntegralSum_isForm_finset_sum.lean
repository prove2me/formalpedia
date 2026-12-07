-- Prove2me | Theorems.hex_a3.hex_a4.Thm_GlobalTheory_CxForm_IntegralSum_isForm_finset_sum
-- name    : GlobalTheory.CxForm.IntegralSum.isForm_finset_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:27:12.8998+00:00
-- url     : https://prove2.me/theorems/a3a4e049-5e90-5a6a-83e7-25b7a88b38c2
-- title:
--   Integral Sum: is Form finset sum
-- statement:
--   The Integral Sum construction uses the is Form finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIntegralFinSumCompact.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIntegralFinSumCompact.lean#L24-L30

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
import Definitions.hex_d2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.IntegralSum
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxForm.IntegralSum.isForm_finset_sum {κ : Type} (s : Finset κ) (α : κ → A.Fld) (h : ∀ j ∈ s, A.IsForm (α j)) :
    A.IsForm (∑ j ∈ s, α j) := by sorry
