-- Prove2me | Theorems.hex_c7.hex_92.Thm_UnitalMIP_povm_outcome_re_sum
-- name    : UnitalMIP.povm_outcome_re_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:34:21.498739+00:00
-- url     : https://prove2.me/theorems/c792fb0c-a9ff-5b16-810a-ea68892a84a6
-- title:
--   Lemma `UnitalMIP.povm_outcome_re_sum`
-- statement:
--   The Lean lemma `UnitalMIP.povm_outcome_re_sum`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   ∑ a, ∑ b, (Matrix.trace
--         (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re = 1
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.povm_outcome_re_sum {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) (x : X) (y : Y) : ∑ a, ∑ b, (Matrix.trace
      (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re = 1 := by sorry
