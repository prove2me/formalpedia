-- Prove2me | Theorems.hex_7f.hex_d1.Thm_GlobalTheory_LocAzumaya_structMat_apply
-- name    : GlobalTheory.LocAzumaya.structMat_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:20.696487+00:00
-- url     : https://prove2.me/theorems/7fd13d87-69af-45a5-b42a-2f3e4febf576
-- title:
--   Loc Azumaya: struct Mat apply
-- statement:
--   The Loc Azumaya construction uses the struct Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L22-L25

import Mathlib
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Module
open GlobalTheory GlobalTheory.LocAzumaya
variable {A Λ : Type*} [CommRing A] [Ring Λ] [Algebra A Λ] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.LocAzumaya.structMat_apply (b : Basis ι A Λ) (k l i j : ι) :
    structMat b (k, l) (i, j) = b.repr (b i * b l * b j) k := by sorry
