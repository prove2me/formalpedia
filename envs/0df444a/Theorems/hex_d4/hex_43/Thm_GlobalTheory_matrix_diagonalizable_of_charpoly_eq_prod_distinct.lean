-- Prove2me | Theorems.hex_d4.hex_43.Thm_GlobalTheory_matrix_diagonalizable_of_charpoly_eq_prod_distinct
-- name    : GlobalTheory.matrix_diagonalizable_of_charpoly_eq_prod_distinct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:45:38.166136+00:00
-- url     : https://prove2.me/theorems/d443c8b4-d065-4160-8163-c2b33f873739
-- title:
--   Global Theory: matrix diagonalizable of charpoly eq prod distinct
-- statement:
--   The Global Theory construction uses the matrix diagonalizable of charpoly eq prod distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixDiagonalizableOfCharpolyEqProdDistinct.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixDiagonalizableOfCharpolyEqProdDistinct.lean#L6-L35

import Mathlib
import Definitions.hex_74.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixDiagonalizableOfCharpolyEqProdDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.matrix_diagonalizable_of_charpoly_eq_prod_distinct (K : Type) [Field K] (n : ℕ)
    (γ : Matrix (Fin n) (Fin n) K) (ν : Fin n → K) (hν : Function.Injective ν)
    (hγ : γ.charpoly = ∏ k, (X - C (ν k))) :
    ∃ y : GL (Fin n) K, γ * (y : Matrix (Fin n) (Fin n) K) = (y : Matrix (Fin n) (Fin n) K) * Matrix.diagonal ν := by sorry
