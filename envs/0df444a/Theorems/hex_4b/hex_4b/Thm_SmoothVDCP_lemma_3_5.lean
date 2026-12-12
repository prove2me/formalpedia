-- Prove2me | Theorems.hex_4b.hex_4b.Thm_SmoothVDCP_lemma_3_5
-- name    : SmoothVDCP.lemma_3_5
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:44:58.826602+00:00
-- url     : https://prove2.me/theorems/4b4b5a23-32f6-58ed-9809-3f49226bdcfb
-- title:
--   Lemma 3.5 — binomial basis for maps $\mathbb Z_p\to\mathbb Z_p^n$
-- statement:
--   Let $p$ be a prime and $n\in\mathbb N$. For $x\in\mathbb Z_p$, $\binom{x}{d}$ denotes the binomial coefficient of the representative of $x$ in $\{0,\dots,p-1\}$, reduced mod $p$.
--
--   1. Every map $g:\mathbb Z_p\to\mathbb Z_p^n$ with $g(0)=0$ satisfies, for all $x\in\mathbb Z_p$,
--   $$g(x)=\sum_{d=1}^{p-1}\binom{x}{d}\mathbf a^{(d)},\qquad \mathbf a^{(d)}=\sum_{x=0}^{d}(-1)^{d-x}\binom{d}{x}g(x).$$
--   2. The expression is unique: if $g(x)=\sum_{d=1}^{p-1}\binom{x}{d}\mathbf b^{(d)}$ for all $x$, then $\mathbf b^{(d)}=\mathbf a^{(d)}$ for $1\le d\le p-1$.
--   3. If $g(1),\dots,g(p-1)$ are independent and uniform in $\mathbb Z_p^n$, then $\mathbf a^{(1)},\dots,\mathbf a^{(p-1)}$ are independent and uniform in $\mathbb Z_p^n$.
--
--   The binomial basis is the coordinate system in which the algorithm clears the nonlinear part of a label one degree at a time.
--
--   **Formalization Note** Item 3 is stated as an equality of distributions: the push-forward of the uniform distribution on maps with $g(0)=0$ under $g\mapsto(\mathbf a^{(1)},\dots,\mathbf a^{(p-1)})$ is uniform on $(\mathbb Z_p^n)^{p-1}$.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §3.2, Lemma 3.5

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

/-- **Lemma 3.5 (binomial basis)**, arXiv:2611.18857v1, §3.2. For a prime `p`:
(1) every `g : ℤ_p → ℤ_p^n` with `g(0) = 0` satisfies
`g(x) = ∑_{d=1}^{p-1} \binom{x}{d} a^{(d)}` with `a^{(d)} = ∑_{x=0}^{d} (-1)^{d-x}\binom{d}{x} g(x)`;
(2) this expression is unique; (3) if `g(1), …, g(p-1)` are independent and uniform, then so
are `a^{(1)}, …, a^{(p-1)}`. -/
theorem lemma_3_5 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (∀ g : ZMod p → (Fin n → ZMod p), g 0 = 0 →
        ∀ x : ZMod p, g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • binomCoeff g d) ∧
    (∀ (g : ZMod p → (Fin n → ZMod p)) (b : ℕ → (Fin n → ZMod p)),
        (∀ x : ZMod p, g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • b d) →
        ∀ d ∈ Finset.Icc 1 (p - 1), b d = binomCoeff g d) ∧
    PMF.map (fun g : Vanishing p (Fin n → ZMod p) =>
        fun d : Fin (p - 1) => binomCoeff g.1 (d.val + 1)) (PMF.uniformOfFintype _) =
      PMF.uniformOfFintype (Fin (p - 1) → Fin n → ZMod p) := by sorry

end SmoothVDCP
