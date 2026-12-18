-- Prove2me | Theorems.hex_5f.hex_77.Thm_StreamDQI_lemma_C_2
-- name    : StreamDQI.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:10.39375+00:00
-- url     : https://prove2.me/theorems/5f7763b6-bbee-5116-9c68-e73e3a39427f
-- title:
--   Lemma C.2 (p. 39): each jet incidence costs at most D(B+1)·binom(⌈D/R⌉+ℓ, ℓ)·Λ_R(W+D) linear conditions
-- statement:
--   Let $r\ge\ell\ge1$, $R=r-\ell+1$, integers $D\ge1$, $B,W\ge0$, and let $\mathcal Q\subseteq\mathbb F_q[X,Y_0,\dots,Y_r]$ be spanned by finitely many monomials of total $Y$-degree at most $B$ and tail weight at most $W$. For each incidence $(u,y)\in\mathbb F_q\times\Sigma$ there is a system of at most $D(B+1)\binom{\lceil D/R\rceil+\ell}{\ell}\Lambda_R(W+D)$ homogeneous linear conditions on $\mathcal Q$ such that, if $J_\ell P(u)=y$ and $Q\in\mathcal Q$ satisfies them, then $Q(u+Z,P(u+Z),P^{(1)}(u+Z),\dots,P^{(r)}(u+Z))\equiv0\pmod{Z^D}$ (C.3).
--
--   Differences from the source:
--   - encoding: Q(u+Z, P(u+Z), …, P^{(r)}(u+Z)) ≡ 0 (mod Z^D) → X^D divides F_{Q,P}(X + u) in 𝔽_q[X]; reason: the same polynomial in the variable Z = X
--   - encoding: a finite-dimensional space spanned by monomials → the span of a finite set of monomials; reason: a finite-dimensional space spanned by monomials is spanned by finitely many of them
-- source:
--   arXiv:2610.01902v2, Lemma C.2, p. 39

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

open Polynomial

namespace StreamDQI

/-- **Lemma C.2** ([BCP+26, Lemma 3.1] and [Jer26, Lemma 3.2]; arXiv:2610.01902v2, p. 39).
Let `r ≥ ℓ ≥ 1`, `R = r − ℓ + 1`, `D ≥ 1`, `B, W ≥ 0`, and let `Q ⊆ 𝔽_q[X, Y_0, …, Y_r]` be the
span of a finite set of monomials of total `Y`-degree at most `B` and tail weight
`∑_{k>ℓ} (k − ℓ) b_k` at most `W`. For each incidence `(u, y) ∈ 𝔽_q × Σ` there is a system of at
most `D (B + 1) binom(⌈D/R⌉ + ℓ, ℓ) Λ_R(W + D)` homogeneous linear conditions on `Q` such that,
whenever `J_ℓ P(u) = y` and `Q ∈ Q` satisfies them,
`Q(u + Z, P(u + Z), P^{(1)}(u + Z), …, P^{(r)}(u + Z)) ≡ 0 (mod Z^D)` (C.3). -/
theorem lemma_C_2 (q ℓ r : ℕ) [Fact q.Prime] (hℓ : 1 ≤ ℓ) (hr : ℓ ≤ r) (D B W : ℕ)
    (hD : 1 ≤ D) (Ms : Finset (IVar r →₀ ℕ))
    (hMs : ∀ m ∈ Ms, monoYDeg m ≤ B ∧ monoTailWt ℓ m ≤ W) (u : ZMod q) (y : Sym q ℓ) :
    ∃ cond : Finset (monoSpan q r Ms →ₗ[ZMod q] ZMod q),
      cond.card ≤ D * (B + 1) * (⌈(D : ℝ) / ((r - ℓ + 1 : ℕ) : ℝ)⌉₊ + ℓ).choose ℓ *
        LambdaR (r - ℓ + 1) ((W : ℤ) + D) ∧
      ∀ Q : monoSpan q r Ms, (∀ φ ∈ cond, φ Q = 0) → ∀ P : (ZMod q)[X], jet ℓ P u = y →
        X ^ D ∣ (specialize P (Q : MvPolynomial (IVar r) (ZMod q))).comp (X + C u) := by sorry

end StreamDQI
