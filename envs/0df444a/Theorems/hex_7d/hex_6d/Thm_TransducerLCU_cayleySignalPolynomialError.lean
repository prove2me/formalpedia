-- Prove2me | Theorems.hex_7d.hex_6d.Thm_TransducerLCU_cayleySignalPolynomialError
-- name    : TransducerLCU.cayleySignalPolynomialError
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T19:46:41.561313+00:00
-- url     : https://prove2.me/theorems/7d6d7eb1-cfd9-5e7f-b67e-e15bc792b0fd
-- title:
--   Cayley inverse-polynomial error for Hermitian matrices
-- statement:
--   Let $Y$ be Hermitian with $\|Y\|\le\rho$ for $\rho>0$. Put $V=\mathrm{Cay}(Y)$ and $Z=(V^\dagger-V)/(2i)$. If a real polynomial $P$ satisfies $|P(2b/(1+b^2))-b/(16\rho)|\le\delta$ for every $b\in[-\rho,\rho]$, then $\|P(Z)-Y/(16\rho)\|\le\delta$. This transfers the inverse-Cayley polynomial approximation from the scalar domain to operator norm.
-- source:
--   https://arxiv.org/abs/2609.40073v1, Sec. 4.2, Eqs. (184)–(185), and Lemma A.2.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix Polynomial TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.cayleySignalPolynomialError
    {Sys : Type} [Fintype Sys] [DecidableEq Sys] (Y : Matrix Sys Sys ℂ)
    (hY : Y.IsHermitian) (P : ℝ[X]) (ρ δ : ℝ)
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hNorm : ‖Y‖ ≤ ρ)
    (hPoly : ∀ b : ℝ, -ρ ≤ b → b ≤ ρ →
      |P.eval (2 * b / (1 + b ^ 2)) - b / (16 * ρ)| ≤ δ) :
    let V := cayley Y
    let Z := ((2 * Complex.I)⁻¹ : ℂ) • (Vᴴ - V)
    ‖aeval Z (P.map Complex.ofRealHom) - (((16 * ρ)⁻¹ : ℝ) : ℂ) • Y‖ ≤ δ := by sorry
