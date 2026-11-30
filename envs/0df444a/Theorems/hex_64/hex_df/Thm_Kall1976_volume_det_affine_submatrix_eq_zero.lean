-- Prove2me | Theorems.hex_64.hex_df.Thm_Kall1976_volume_det_affine_submatrix_eq_zero
-- name    : Kall1976.volume_det_affine_submatrix_eq_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:31:14.80697+00:00
-- url     : https://prove2.me/theorems/64df3681-7ef2-5a37-9b42-b402233d822e
-- title:
--   Singular basis matrices of an affine family form a Lebesgue-null set
-- statement:
--   Let $F:\mathbb R^r\to\mathbb R^{m\times n}$ be an affine map, $t\mapsto F(t)=F_0+\sum_{k=1}^r t_kF_k$, and let $\tau:\{1,\dots,m\}\to\{1,\dots,n\}$ select $m$ columns, giving the square matrices $B_\tau(t)=(F(t)_{\cdot\tau(1)},\dots,F(t)_{\cdot\tau(m)})$. If $\det B_\tau(t_0)\neq0$ for a single point $t_0\in\mathbb R^r$, then the set of parameters at which this basis is singular has Lebesgue measure zero:
--   $$
--   \lambda^r\bigl(\{t\in\mathbb R^r:\det B_\tau(t)=0\}\bigr)=0 .
--   $$
--
--   Since the determinant is a polynomial in $t$ that does not vanish identically, its zero set is null. This is the fact Kall uses after Assumption A1: a basis that is nonsingular at one point of $T$ is nonsingular almost surely whenever the parameter law has a Lebesgue density.
-- source:
--   Kall, Stochastic Linear Programming, Springer 1976, Chapter II §1, discussion of Assumption A1 and the almost nonsingular bases enumerated before Theorem 8 (printed pp. 28-29 / PDF34-35).

import Mathlib

open MeasureTheory Matrix

namespace Kall1976

theorem volume_det_affine_submatrix_eq_zero {r m n : ℕ}
    (F : (Fin r → ℝ) →ᵃ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (τ : Fin m → Fin n) (t₀ : Fin r → ℝ) (h₀ : ((F t₀).submatrix id τ).det ≠ 0) :
    volume {t : Fin r → ℝ | ((F t).submatrix id τ).det = 0} = 0 := by sorry

end Kall1976
