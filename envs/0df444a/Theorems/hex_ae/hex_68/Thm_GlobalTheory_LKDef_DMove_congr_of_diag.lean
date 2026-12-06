-- Prove2me | Theorems.hex_ae.hex_68.Thm_GlobalTheory_LKDef_DMove_congr_of_diag
-- name    : GlobalTheory.LKDef.DMove.congr_of_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:37.626663+00:00
-- url     : https://prove2.me/theorems/ae68c135-0d26-5a24-8c9f-b74c8655764f
-- title:
--   DMove: congr of diag
-- statement:
--   The DMove construction uses the congr of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialMoveDefiniteSimilitudePairMarked.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialMoveDefiniteSimilitudePairMarked.lean#L59-L82

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveMarkOfIrreducible
import Definitions.hex_ef.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
import Definitions.hex_f0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallyRealEvenNegPlacesLocalNormStatement
import Definitions.hex_00.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldConjExtendsOfAdjoinAbsSqStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicUnitCarryingFormToNormMultipleStatement
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivialOverRealsOfGramCongruentStatement
import Definitions.hex_2c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvaluStatement
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalSignOfPositiveEigenvectorOnePositiveStatement
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEqStatement
import Definitions.hex_34.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZeroStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedSimilitudePairMinpolyRootsNormSqEqStatement
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
import Definitions.hex_21.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMoveDefiniteSimilitudePairMarked
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.DMove
open GlobalTheory.LKMid.MoveMark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.LKDef.DMove.congr_of_diag {n : ℕ} (A h : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hdet : A.det ≠ 0)
    (Z : GL (Fin n) ℂ) (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0)
    (hZ : (Z : Matrix (Fin n) (Fin n) ℂ)ᴴ * h * (Z : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => (r i : ℂ)))
    (hc : Fintype.card {i // 0 < r i} = sigPosH hA) :
    ∃ W : GL (Fin n) ℂ, h = (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (W : Matrix (Fin n) (Fin n) ℂ) := by sorry
