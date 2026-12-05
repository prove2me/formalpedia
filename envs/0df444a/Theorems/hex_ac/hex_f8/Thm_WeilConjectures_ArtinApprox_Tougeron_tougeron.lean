-- Prove2me | Theorems.hex_ac.hex_f8.Thm_WeilConjectures_ArtinApprox_Tougeron_tougeron
-- name    : WeilConjectures.ArtinApprox.Tougeron.tougeron
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:38.613825+00:00
-- url     : https://prove2.me/theorems/acf8e8df-a144-505b-8ead-89d0005ee32a
-- title:
--   Tougeron's implicit function theorem in a henselian local ring
-- statement:
--   Let $R$ be a henselian local ring, $\mathfrak a\subseteq\mathfrak m_R$, $f_1,\dots,f_h\in R[y_\sigma]$, a choice of $h$ columns, $y_0\in R^\sigma$ and $\delta$ the corresponding jacobian minor at $y_0$. If $f(y_0)\in\delta^2\mathfrak a$, there is $y$ with $f(y)=0$, $y-y_0\in\delta\mathfrak a$, and $y_j=y_{0,j}$ outside the chosen columns.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemmas 5.10 and 5.11 (Tougeron), pp. 47–48 (Numdam PDF pp. 26–27). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Proposition 3.2 (Tougeron implicit function theorem, henselian case), p. 35. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open MvPolynomial IsLocalRing
universe u

theorem WeilConjectures.ArtinApprox.Tougeron.tougeron {R : Type u} [CommRing R] [HenselianLocalRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {h : ℕ} (f : Fin h → MvPolynomial σ R) (col : Fin h → σ) (𝔞 : Ideal R)
    (h𝔞 : 𝔞 ≤ maximalIdeal R) (y₀ : σ → R)
    (hf : ∀ i, eval y₀ (f i) ∈ Ideal.span
      {(Matrix.of fun i k ↦ eval y₀ (pderiv (col k) (f i))).det ^ 2} * 𝔞) :
    ∃ y : σ → R, (∀ i, eval y (f i) = 0) ∧
      (∀ j, y j - y₀ j ∈ Ideal.span {(Matrix.of fun i k ↦ eval y₀ (pderiv (col k) (f i))).det} * 𝔞) ∧
      ∀ j, j ∉ Set.range col → y j = y₀ j := by sorry
