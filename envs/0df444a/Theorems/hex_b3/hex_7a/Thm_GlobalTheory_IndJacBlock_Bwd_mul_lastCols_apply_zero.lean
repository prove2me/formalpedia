-- Prove2me | Theorems.hex_b3.hex_7a.Thm_GlobalTheory_IndJacBlock_Bwd_mul_lastCols_apply_zero
-- name    : GlobalTheory.IndJacBlock.Bwd.mul_lastCols_apply_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:42:29.631991+00:00
-- url     : https://prove2.me/theorems/b37a6046-6aab-56bd-a878-ccfe543434f4
-- title:
--   Bwd: mul last Cols apply zero
-- statement:
--   The Bwd construction uses the mul last Cols apply zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L29-L34

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Bwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.Bwd.mul_lastCols_apply_zero {n d : ℕ} (D : Matrix (Fin n) (Fin n) k) (i : Fin n) (j : Fin d) (hj : (j : ℕ) < d - n) :
    (D * FullRankCoinv.Y0 k n d) i j = 0 := by sorry
