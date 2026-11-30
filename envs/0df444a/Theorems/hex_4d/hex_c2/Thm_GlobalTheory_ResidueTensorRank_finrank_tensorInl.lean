-- Prove2me | Theorems.hex_4d.hex_c2.Thm_GlobalTheory_ResidueTensorRank_finrank_tensorInl
-- name    : GlobalTheory.ResidueTensorRank.finrank_tensorInl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:01.115817+00:00
-- url     : https://prove2.me/theorems/4dc200e6-a4ad-4594-b6fd-15ac87609edd
-- title:
--   Residue Tensor Rank: finrank tensor Inl
-- statement:
--   The Residue Tensor Rank construction uses the finrank tensor Inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTensorResidueDegree.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTensorResidueDegree.lean#L17-L24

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

theorem GlobalTheory.ResidueTensorRank.finrank_tensorInl : ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.Pullback.Triplet f g), @Module.finrank (X.residueField T.x) T.tensor _ _ T.tensorInl.hom.toModule = g.residueDegree T.y := by sorry
