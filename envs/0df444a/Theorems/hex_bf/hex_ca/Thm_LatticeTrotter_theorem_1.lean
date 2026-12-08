-- Prove2me | Theorems.hex_bf.hex_ca.Thm_LatticeTrotter_theorem_1
-- name    : LatticeTrotter.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:49.604654+00:00
-- url     : https://prove2.me/theorems/bfca7832-e769-5503-a025-f3218c59813e
-- title:
--   Theorem 1: order conditions for canonical product formulas (four equivalent conditions; $\mathscr R$, $\mathscr T$ unique)
-- statement:
--   Let $H=A+B$ with $A,B$ Hermitian, let $p\ge1$ be an integer and $\mathscr S$ a canonical product formula for $H=A+B$. The following are equivalent:
--   1. $\mathscr S(t)=e^{-itH}+O(t^{p+1})$;
--   2. $\mathscr S^{(j)}(0)=(-iH)^j$ for all $0\le j\le p$;
--   3. there is an infinitely differentiable $\mathscr R$ with $\mathscr R^{(j)}(0)=0$ for $0\le j\le p-1$ such that $\mathscr S(t)=e^{-itH}+\int_0^te^{-i(t-\tau)H}\mathscr R(\tau)d\tau$ for all $t$ (23);
--   4. there is an infinitely differentiable $\mathscr T$ with $\mathscr T^{(j)}(0)=0$ for $0\le j\le p-1$ such that $\mathscr S(t)=e^{-itH}+\int_0^te^{-i(t-\tau)H}\mathscr S(\tau)\mathscr T(\tau)d\tau$ for all $t$ (24).
--
--   Furthermore $\mathscr R(t)=\frac{d}{dt}\mathscr S(t)-(-iH)\mathscr S(t)$ and $\mathscr T(t)=\mathscr S(t)^\dagger\mathscr R(t)$ are uniquely determined: any continuous function satisfying (23) (resp. (24)) for all $t$ equals them.
--
--   Differences from the source:
--   - generalization: R and T are uniquely determined (in the setting of conditions 3-4, infinitely differentiable functions) → every continuous R (resp. T) satisfying the integral identity for all t equals S' − (−iH)S (resp. S†(S' − (−iH)S)); reason: uniqueness among continuous functions implies uniqueness among infinitely differentiable ones
--   - encoding: F(t) = O(t^{p+1}) (as t → 0) → F =O[𝓝 0] (t ↦ |t|^{p+1}) (Asymptotics.IsBigO); reason: the order conditions are local at t = 0; |t|^{p+1} and t^{p+1} have the same norm
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Theorem 1, Supplementary Material p. S4 (PDF 11)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Theorem 1 (order conditions for canonical product formulas; arXiv:1901.00564v2,
Supplementary Material p. S4, PDF 11). For Hermitian `A`, `B`, `H = A + B`, a canonical formula
`S` and an integer `p ≥ 1`, the four conditions are equivalent:
(1) `S(t) = e^{−itH} + O(t^{p+1})`; (2) `S^{(j)}(0) = (−iH)^j` for `0 ≤ j ≤ p`;
(3) `S(t) = e^{−itH} + ∫_0^t e^{−i(t−τ)H} R(τ) dτ` for some `C^∞` `R` with `R^{(j)}(0) = 0`,
`0 ≤ j ≤ p − 1`; (4) the same with `S(τ)T(τ)` in place of `R(τ)`.
Moreover `R = S' − (−iH)S` and `T = S†R` are uniquely determined. -/
theorem theorem_1 {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (F : Formula) (p : ℕ) (hp : 1 ≤ p) :
    List.TFAE
      [F.HasOrderFor A B p,
       ∀ j : ℕ, j ≤ p → iteratedDeriv j (F.eval A B) 0 = (-(Complex.I) • (A + B)) ^ j,
       ∃ R : ℝ → Matrix ι ι ℂ, ContDiff ℝ ∞ R ∧
         (∀ j : ℕ, j ≤ p - 1 → iteratedDeriv j R 0 = 0) ∧
         ∀ t : ℝ, F.eval A B t = U (A + B) t + ∫ τ in (0 : ℝ)..t, U (A + B) (t - τ) * R τ,
       ∃ T : ℝ → Matrix ι ι ℂ, ContDiff ℝ ∞ T ∧
         (∀ j : ℕ, j ≤ p - 1 → iteratedDeriv j T 0 = 0) ∧
         ∀ t : ℝ, F.eval A B t =
           U (A + B) t + ∫ τ in (0 : ℝ)..t, U (A + B) (t - τ) * (F.eval A B τ * T τ)] ∧
    (∀ R : ℝ → Matrix ι ι ℂ, Continuous R →
      (∀ t : ℝ, F.eval A B t = U (A + B) t + ∫ τ in (0 : ℝ)..t, U (A + B) (t - τ) * R τ) →
      ∀ t : ℝ, R t = F.R A B t) ∧
    (∀ T : ℝ → Matrix ι ι ℂ, Continuous T →
      (∀ t : ℝ, F.eval A B t =
        U (A + B) t + ∫ τ in (0 : ℝ)..t, U (A + B) (t - τ) * (F.eval A B τ * T τ)) →
      ∀ t : ℝ, T t = (F.eval A B t)ᴴ * F.R A B t) := by sorry

end LatticeTrotter
