-- Prove2me | Theorems.hex_49.hex_ee.Thm_WeilConjectures_ArtinApprox_Lemma512_T_K_prime_exists_of_finite
-- name    : WeilConjectures.ArtinApprox.Lemma512.T_K_prime.exists_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:02.117284+00:00
-- url     : https://prove2.me/theorems/49ee5ca4-d226-51d4-a3e4-c8d57d99d5df
-- title:
--   `T_K'` for finite index types
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. Under `T_K' K n`, the conclusion holds for systems indexed by arbitrary finite types of equations and unknowns.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.1 and its proof by induction on n, p. 15–17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

open WeilConjectures WeilConjectures.ArtinApprox
open IsLocalRing
universe u
variable {K : Type u} [Field K]

theorem WeilConjectures.ArtinApprox.Lemma512.T_K_prime.exists_of_finite {n : ℕ} (h : T_K' K n) (R : Subalgebra K (MvPowerSeries (Fin n) K))
    [HenselianLocalRing R] (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0)
    {ι ρ : Type*} [Finite ι] [Finite ρ] (F : ρ → MvPolynomial (Fin n ⊕ ι) K)
    (ŷ : ι → MvPowerSeries (Fin n) K)
    (hF : ∀ e, MvPolynomial.aeval (Sum.elim MvPowerSeries.X ŷ) (F e) = 0) (c : ℕ) :
    ∃ yt : ι → R,
      (∀ e, MvPolynomial.aeval (Sum.elim MvPowerSeries.X fun j ↦ (yt j : MvPowerSeries (Fin n) K))
        (F e) = 0) ∧
      ∀ j, (yt j : MvPowerSeries (Fin n) K) - ŷ j ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c := by sorry
