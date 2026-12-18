-- Prove2me | Theorems.hex_84.hex_d2.Thm_DistMonogamy_theorem_18
-- name    : DistMonogamy.theorem_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:08.803628+00:00
-- url     : https://prove2.me/theorems/84d21a94-5af8-57af-bb2d-ed428a426520
-- title:
--   Theorem 18: dimension-dependent lower bound (S2.5) on the asymptotic erasure-simulation error, $c=2d/(d-1)$
-- statement:
--   Let $0\le\gamma<\lambda\le\frac12$ and let $d\ge2$ be the input dimension of the target $\mathcal N_\lambda$ (the resource $\mathcal N_\gamma$ has input $\mathbb C^{d'}$). For every sequence of encoder–decoder channels $\{(\mathcal E_n,\mathcal D_n)\}$, with $c=\frac{2d}{d-1}$,
--   $$\liminf_{n\to\infty}\tfrac12\big\|J_{\mathcal N_\lambda}-J_{\mathcal D_n\circ\mathcal N_\gamma^{\otimes n}\circ\mathcal E_n}\big\|_1\ \ge\ \lambda-\frac12\Big(\sqrt{[c(1-\gamma)-\gamma]^2+4\lambda c(1-\gamma)}-[c(1-\gamma)-\gamma]\Big).$$
--
--   Differences from the source:
--   - generalization: resource N_γ with the same input dimension d as the target N_λ → resource input dimension d' arbitrary, target input dimension d; reason: the proof (Lemma 7 for N_γ of any dimension, Corollary 4, Lemmas 5–6, Lemma 8 / Proposition 17 for the target) never uses d' = d; d' = d gives the paper's statement
--   - reading: 'let d be the input dimension' (no lower bound printed) → 2 ≤ d; reason: c = 2d/(d−1) needs d ≥ 2; at d = 1 the target's Choi state is classical and preparable, so the bound fails
--   - encoding: lim inf_{n→∞} ½‖J_{N_λ} − J_{D_n∘N_γ^{⊗n}∘E_n}‖₁ ≥ bound → ∀ b < bound, ∀ᶠ n in atTop, b ≤ simError … (n); reason: this is the definition of liminf ≥ bound and avoids Lean's junk value of Filter.liminf on a non-cobounded real sequence; equivalent for every real sequence
--   - encoding: encoders E_n : A′ → A^{⊗n}, decoders D_n : B^{⊗n} → B′, n ≥ 1 → channels E n : MatrixMap (Fin d) (Fin n → Fin d') ℂ, D n on Fin n → (Fin d' ⊕ Unit), indexed by n : ℕ from 0; reason: A^{⊗n} is the index type Fin n → A; the n = 0 term does not affect a limit
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Theorem 18, p. 10

import Mathlib
import Definitions.hex_ea.hex_1e.Def_DistMonogamy_Simulates
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

open Filter

namespace DistMonogamy

/-- Theorem 18, arXiv:2607.08591v2, p. 10, Eq. (S2.5). Let `0 ≤ γ < λ ≤ 1/2` and let `d ≥ 2` be
the input dimension of the target `N_λ` (the resource `N_γ` has input `ℂ^{d'}`, any `d'`).
For every sequence of encoder–decoder channels `(E_n, D_n)`,
`liminf_{n→∞} ½ ‖J_{N_λ} − J_{D_n ∘ N_γ^{⊗n} ∘ E_n}‖₁
  ≥ λ − ½ (√([c(1−γ) − γ]² + 4λ c(1−γ)) − [c(1−γ) − γ])` with `c = 2d/(d−1)`.
The liminf bound is stated as: every `b` below the bound is eventually below the error. -/
theorem theorem_18 (d d' : ℕ) (hd : 2 ≤ d) (γ lam : ℝ) (hγ : 0 ≤ γ) (hγlam : γ < lam)
    (hlam : lam ≤ 1 / 2)
    (E : ∀ n : ℕ, MatrixMap (Fin d) (Fin n → Fin d') ℂ)
    (D : ∀ n : ℕ, MatrixMap (Fin n → (Fin d' ⊕ Unit)) (Fin d ⊕ Unit) ℂ)
    (hE : ∀ n, IsChannel (E n)) (hD : ∀ n, IsChannel (D n)) :
    ∀ b : ℝ, b < lam - (Real.sqrt ((2 * d / (d - 1) * (1 - γ) - γ) ^ 2 +
          4 * lam * (2 * d / (d - 1) * (1 - γ))) - (2 * d / (d - 1) * (1 - γ) - γ)) / 2 →
      ∀ᶠ n in atTop,
        b ≤ simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n) := by sorry

end DistMonogamy
