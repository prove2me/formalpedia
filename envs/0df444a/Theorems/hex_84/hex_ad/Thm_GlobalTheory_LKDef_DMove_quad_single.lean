-- Prove2me | Theorems.hex_84.hex_ad.Thm_GlobalTheory_LKDef_DMove_quad_single
-- name    : GlobalTheory.LKDef.DMove.quad_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:06.20677+00:00
-- url     : https://prove2.me/theorems/84ad3ba9-ca11-5c8f-9c02-bdca31a77176
-- title:
--   DMove: quad single
-- statement:
--   The DMove construction uses the quad single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialMoveDefiniteSimilitudePairMarked.lean#L402-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialMoveDefiniteSimilitudePairMarked.lean#L402-L404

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

theorem GlobalTheory.LKDef.DMove.quad_single {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    (star (Pi.single i (1 : ℂ) : Fin n → ℂ) ⬝ᵥ (Matrix.diagonal (fun k => (r k : ℂ)) *ᵥ Pi.single i 1)).re = r i := by sorry
