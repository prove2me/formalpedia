-- Prove2me | Theorems.hex_a4.hex_35.Thm_GlobalTheory_PencilDisc_lineSubst_lin
-- name    : GlobalTheory.PencilDisc.lineSubst_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:55:51.34805+00:00
-- url     : https://prove2.me/theorems/a435944a-ebb3-56ae-b52a-87c5a08b2dcb
-- title:
--   Pencil Disc: line Subst lin
-- statement:
--   The Pencil Disc construction uses the line Subst lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotSquareLinearFactorOfPencilLineDiscriminantNeZ.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotSquareLinearFactorOfPencilLineDiscriminantNeZ.lean#L50-L56

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_62.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotSquareLinearFactorOfPencilLineDiscriminantNeZ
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
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
open GlobalTheory GlobalTheory.PencilDisc

theorem GlobalTheory.PencilDisc.lineSubst_lin {K : Type} [Field K] {N : ℕ} (a b y : Fin N → K) :
    lineSubst a b (lin y) = Polynomial.C (∑ j, a j * y j) + Polynomial.C (∑ j, b j * y j) * Polynomial.X := by sorry
