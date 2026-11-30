-- Prove2me | Theorems.hex_c3.hex_dd.Thm_IDPDilation_proposition_24_explicit
-- name    : IDPDilation.proposition_24_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:22:35.840315+00:00
-- url     : https://prove2.me/theorems/c3dd2fe4-7a2b-5a71-aced-c59a1a087077
-- title:
--   Proposition 24 of [Lig26], explicit form: periods for bounded dual treedepth can be forced to be at least $2^{\Delta^{2^{d-5}}-1}$
-- statement:
--   Let $d\ge5$ and $\Delta\ge1$ with $\Delta^{2^{d-5}}\ge8$. There are $m,n$, a matrix $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ of dual treedepth at most $d$ and a cost vector $c\in\mathbb Z^n$ such that, for the linear objective $f(x)=c^\top x$ on $x\ge0$ (and $\infty$ otherwise), every positive integer $M$ for which the value function
--
--   $$b\mapsto\min\{c^\top x: Ax=Mb,\ x\in\mathbb Z^n_{\ge0}\}$$
--
--   is convex extensible along every line satisfies
--
--   $$M\ge2^{\Delta^{2^{d-5}}-1}.$$
--
--   This is the explicit form of the bound $M\ge2^{\Delta^{\Omega(2^d)}}$ of Proposition 24 of [Lig26], which shows that the period of Corollary 13 for matrices of bounded dual treedepth is almost tight: it must be doubly exponential in $d$. It combines `IDPDilation.proposition_24` (divisibility by $\mathrm{lcm}\{1,\dots,\Delta^{2^{d-5}}-1\}$) with Nair's inequality $\mathrm{lcm}\{1,\dots,U\}\ge2^U$ for $U\ge7$.
--
--   **Formalization Note** Dual treedepth is `IDPDilation.DualTDLe`; the objective is a `SepConvexExt` with coordinates $c_jx$ on $x\ge0$ and $\top$ otherwise; the value function is `valueFn A f 0 M`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, Proposition 24: 'For any d, ∆ ∈ Z≥0, there exists a constraint matrix A ∈ {−∆, ..., ∆}^{m×n} with dual treedepth at most d and objective vector c ∈ Z^n, so that all positive integers M for which b ↦ min{c^T x | Ax = b, x ∈ Z^n_{≥0}} is convex extensible along any line on MZ^m must satisfy M ≥ 2^{∆^{Ω(2^d)}}.' Proof: m' = 2^{d−5}, Γ = ∆^{m'} − 1, L = lcm{1,...,Γ} = 2^{Ω(Γ)} [40] (Nair).

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_24_explicit (d Δ : ℕ) (hd : 5 ≤ d) (hΔ : 1 ≤ Δ)
    (hU : 8 ≤ Δ ^ (2 ^ (d - 5))) :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (cost : Fin n → ℤ) (f : SepConvexExt n),
      (∀ i j, |A i j| ≤ (Δ : ℤ)) ∧ DualTDLe A d Finset.univ ∧
      (∀ (j : Fin n) (x : ℝ), f.coord j x = if 0 ≤ x then (((cost j : ℝ) * x : ℝ) : EReal) else ⊤) ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ Lline : AffineSubspace ℝ (Fin m → ℝ), Module.finrank ℝ Lline.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f 0 M) {z | castVec z ∈ Lline}) →
        2 ^ (Δ ^ (2 ^ (d - 5)) - 1) ≤ M := by sorry

end IDPDilation
