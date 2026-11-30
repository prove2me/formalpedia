-- Prove2me | Theorems.hex_56.hex_d4.Thm_GlobalTheory_ResidueTensorRank_finrank_pushout_inl
-- name    : GlobalTheory.ResidueTensorRank.finrank_pushout_inl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:58:57.478298+00:00
-- url     : https://prove2.me/theorems/56d46bb9-a956-4fb5-a70c-da6750f4c259
-- title:
--   Residue Tensor Rank: finrank pushout inl
-- statement:
--   The Residue Tensor Rank construction uses the finrank pushout inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTensorResidueDegree.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTensorResidueDegree.lean#L6-L15

import Mathlib
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTensorResidueDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open GlobalTheory GlobalTheory.ResidueTensorRank

theorem GlobalTheory.ResidueTensorRank.finrank_pushout_inl {K A B P : CommRingCat.{0}} (hK : IsField K) (hA : IsField A) (a : K ⟶ A) (b : K ⟶ B)
    (i : A ⟶ P) (j : B ⟶ P) (h : IsPushout a b i j) :
    @Module.finrank A P _ _ i.hom.toModule = @Module.finrank K B _ _ b.hom.toModule := by sorry
