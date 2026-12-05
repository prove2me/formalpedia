-- Prove2me | Theorems.hex_b0.hex_8e.Thm_WeilConjectures_ArtinApprox_Lemma512_lemma512
-- name    : WeilConjectures.ArtinApprox.Lemma512.lemma512
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:10.918699+00:00
-- url     : https://prove2.me/theorems/b08e763b-9167-55d1-b871-854671c5cb33
-- title:
--   Artin's Lemma 5.12
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. Let $R\subseteq K[[x_0,\dots,x_n]]$ be a henselian local $K$-subalgebra containing the $x_i$ whose maximal ideal consists of the series with zero constant term. Assume `T_K K n`. Let $g,f_1,\dots,f_r\in K[x_0,\dots,x_n,y_1,\dots,y_m]$ and $\hat y\in K[[x]]^m$ with $g(x,\hat y)\neq0$ and $g(x,\hat y)\mid f_i(x,\hat y)$. Then for every $c$ there is $\tilde y\in R^m$ with $f_i(x,\tilde y)=g(x,\tilde y)\,h_i$, $h_i\in R$, and $\tilde y\equiv\hat y$ modulo $(x)^c$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

open WeilConjectures WeilConjectures.ArtinApprox
open IsLocalRing
universe u
variable {K : Type u} [Field K]
local notation "𝕏" => MvPowerSeries.X

theorem WeilConjectures.ArtinApprox.Lemma512.lemma512 {n : ℕ} (hT : T_K K n)
    (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) [hR : HenselianLocalRing R]
    (hX : ∀ i, (𝕏 i : MvPowerSeries (Fin (n + 1)) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    {m r : ℕ} (g : MvPolynomial (Fin (n + 1) ⊕ Fin m) K)
    (f : Fin r → MvPolynomial (Fin (n + 1) ⊕ Fin m) K) (ŷ : Fin m → MvPowerSeries (Fin (n + 1)) K)
    (hg : MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g ≠ 0)
    (hdvd : ∀ i, MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g ∣ MvPolynomial.aeval (Sum.elim 𝕏 ŷ) (f i))
    (c : ℕ) :
    ∃ yt : Fin m → R,
      (∀ i, ∃ h : R,
        MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) (f i) =
          MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) g *
            (h : MvPowerSeries (Fin (n + 1)) K)) ∧
      ∀ j, (yt j : MvPowerSeries (Fin (n + 1)) K) - ŷ j ∈
        Ideal.span (Set.range (𝕏 : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K)) ^ c := by sorry
