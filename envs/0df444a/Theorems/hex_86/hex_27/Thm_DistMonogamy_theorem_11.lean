-- Prove2me | Theorems.hex_86.hex_27.Thm_DistMonogamy_theorem_11
-- name    : DistMonogamy.theorem_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:09.267493+00:00
-- url     : https://prove2.me/theorems/8627fbc7-9d2f-59bb-ab2e-3773d382da2d
-- title:
--   Theorem 11 (quantitative Hastings' conjecture): dimension-independent lower bound $\lambda-\frac12\big(\sqrt{(4-5\gamma)^2+16\lambda(1-\gamma)}-(4-5\gamma)\big)$ on the simulation error
-- statement:
--   Let $0\le\gamma<\lambda\le\frac12$, let the target $\mathcal N_\lambda$ have any input dimension $d\ge2$ and the resource $\mathcal N_\gamma$ any input dimension $d'$. For every sequence of encoder–decoder channels $\{(\mathcal E_n,\mathcal D_n)\}$,
--   $$\liminf_{n\to\infty}\tfrac12\big\|J_{\mathcal N_\lambda}-J_{\mathcal D_n\circ\mathcal N_\gamma^{\otimes n}\circ\mathcal E_n}\big\|_1\ \ge\ \lambda-\frac12\Big(\sqrt{(4-5\gamma)^2+16\lambda(1-\gamma)}-(4-5\gamma)\Big).$$
--
--   Differences from the source:
--   - generalization: resource N_γ with the same input dimension d as the target N_λ → resource input dimension d' arbitrary, target input dimension d; reason: the proof (Lemma 7 for N_γ of any dimension, Corollary 4, Lemmas 5–6, Lemma 8 / Proposition 17 for the target) never uses d' = d; d' = d gives the paper's statement
--   - reading: d = dim A (no lower bound printed) → 2 ≤ d; reason: the statement is about extracting an EPR pair with A and the paper's bounds divide by d − 1; at d = 1, ρ^λ is a classical state that a channel can prepare outright, so the statement fails; d ≥ 2 is the implicit standing assumption
--   - encoding: lim inf_{n→∞} ½‖J_{N_λ} − J_{D_n∘N_γ^{⊗n}∘E_n}‖₁ ≥ bound → ∀ b < bound, ∀ᶠ n in atTop, b ≤ simError … (n); reason: this is the definition of liminf ≥ bound and avoids Lean's junk value of Filter.liminf on a non-cobounded real sequence; equivalent for every real sequence
--   - encoding: encoders E_n : A′ → A^{⊗n}, decoders D_n : B^{⊗n} → B′, n ≥ 1 → channels E n : MatrixMap (Fin d) (Fin n → Fin d') ℂ, D n on Fin n → (Fin d' ⊕ Unit), indexed by n : ℕ from 0; reason: A^{⊗n} is the index type Fin n → A; the n = 0 term does not affect a limit
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Theorem 11, p. 4

import Mathlib
import Definitions.hex_ea.hex_1e.Def_DistMonogamy_Simulates
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

open Filter

namespace DistMonogamy

/-- Theorem 11 (Quantitative Hastings' Conjecture), arXiv:2607.08591v2, p. 4. Let
`0 ≤ γ < λ ≤ 1/2`, the target `N_λ` with any input dimension `d ≥ 2` and the resource `N_γ` with
any input dimension `d'`. For every sequence of encoder–decoder channels `(E_n, D_n)`,
`liminf_{n→∞} ½ ‖J_{N_λ} − J_{D_n ∘ N_γ^{⊗n} ∘ E_n}‖₁
  ≥ λ − ½ (√((4 − 5γ)² + 16λ(1 − γ)) − (4 − 5γ))`.
The liminf bound is stated as: every `b` below the bound is eventually below the error. -/
theorem theorem_11 (d d' : ℕ) (hd : 2 ≤ d) (γ lam : ℝ) (hγ : 0 ≤ γ) (hγlam : γ < lam)
    (hlam : lam ≤ 1 / 2)
    (E : ∀ n : ℕ, MatrixMap (Fin d) (Fin n → Fin d') ℂ)
    (D : ∀ n : ℕ, MatrixMap (Fin n → (Fin d' ⊕ Unit)) (Fin d ⊕ Unit) ℂ)
    (hE : ∀ n, IsChannel (E n)) (hD : ∀ n, IsChannel (D n)) :
    ∀ b : ℝ, b < lam - (Real.sqrt ((4 - 5 * γ) ^ 2 + 16 * lam * (1 - γ)) - (4 - 5 * γ)) / 2 →
      ∀ᶠ n in atTop,
        b ≤ simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n) := by sorry

end DistMonogamy
