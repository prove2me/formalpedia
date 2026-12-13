-- Prove2me | Theorems.hex_b7.hex_6d.Thm_TransducerLCU_hermitianCayleyFeedback
-- name    : TransducerLCU.hermitianCayleyFeedback
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T13:57:14.058485+00:00
-- url     : https://prove2.me/theorems/b76d91c4-83ba-585e-8e58-041707def6b0
-- title:
--   Hermitian block feedback and the Cayley transform
-- statement:
--   Let $Y$ be Hermitian and suppose the blocks $X,Z$ obey $XX^\dagger=I-Y^2$ and $ZX^\dagger=-X^\dagger Y$. Then $I+iY$ is invertible. Set $C=iX^\dagger(I+iY)^{-1}$. The feedback equation is $i(X^\dagger+ZC)=C$, the public block is $-i(Y+XC)=\operatorname{Cay}(Y)$, and the Gram matrix of the stacked input $[I;C]$ is $2(I+Y^2)^{-1}$. The hypotheses arise from a Hermitian unitary split into public and private blocks.
-- source:
--   The block feedback calculation in arXiv:2609.40073v1, Sec. 4.1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem TransducerLCU.hermitianCayleyFeedback {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Y : Matrix A A ℂ) (X : Matrix A B ℂ) (Z : Matrix B B ℂ)
    (hY : Yᴴ = Y) (hXX : X * Xᴴ = 1 - Y * Y) (hZX : Z * Xᴴ = -(Xᴴ * Y)) :
    let R := (1 + Complex.I • Y)⁻¹
    let C := Complex.I • (Xᴴ * R)
    let J := Matrix.fromRows (1 : Matrix A A ℂ) C
    IsUnit (1 + Complex.I • Y) ∧
      Complex.I • (Xᴴ + Z * C) = C ∧
      (-Complex.I) • (Y + X * C) = cayley Y ∧
      Jᴴ * J = (2 : ℂ) • (1 + Y * Y)⁻¹ := by sorry
