-- Prove2me | Theorems.hex_8a.hex_d9.Thm_GlobalTheory_DetEqv_BlockForm_mul_apply_natAdd
-- name    : GlobalTheory.DetEqv.BlockForm.mul_apply_natAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:42.996638+00:00
-- url     : https://prove2.me/theorems/8ad92ac8-eadb-5bd4-b7c6-4d2042e7b086
-- title:
--   Block Form: mul apply nat Add
-- statement:
--   The Block Form construction uses the mul apply nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L49-L55

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]
omit [TopologicalSpace k]

theorem GlobalTheory.DetEqv.BlockForm.mul_apply_natAdd {n x m : ℕ} (X : Matrix (Fin n) (Fin (x + m)) k) (M : Matrix (Fin (x + m)) (Fin (x + m)) k)
    (g : Matrix (Fin m) (Fin m) k) (i : Fin n) (j : Fin m)
    (h0 : ∀ l : Fin x, M (Fin.castAdd m l) (Fin.natAdd x j) = 0)
    (h1 : ∀ l : Fin m, M (Fin.natAdd x l) (Fin.natAdd x j) = g l j) :
    (X * M) i (Fin.natAdd x j) = ∑ l : Fin m, X i (Fin.natAdd x l) * g l j := by sorry
