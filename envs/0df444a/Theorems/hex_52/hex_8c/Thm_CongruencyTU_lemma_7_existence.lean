-- Prove2me | Theorems.hex_52.hex_8c.Thm_CongruencyTU_lemma_7_existence
-- name    : CongruencyTU.lemma_7_existence
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T04:48:28.806875+00:00
-- url     : https://prove2.me/theorems/528c3653-3105-54e4-983b-989e18ee1c9a
-- title:
--   Lemma 7 (Decomposition lemma), existence form: $y-x_0$ splits into $n$ elementary vectors that can be freely combined
-- statement:
--   This is the existence part of the Decomposition Lemma (Lemma 7) of Nägele, Santiago and Zenklusen, stated without its running-time claim.
--
--   Let $T\in\{-1,0,1\}^{k\times n}$ be a totally unimodular matrix, let $b\in\mathbb Z^k$, and let $x_0,y\in\mathbb Z^n$ be two solutions of the system $Tx\le b$. A vector $x\in\mathbb Z^n$ is called *elementary* with respect to $T$ if $d^\top x\in\{-1,0,1\}$ for every $d\in\mathbb Z^n$ that is TU-appendable to $T$, that is, for which the matrix obtained by placing the row $d^\top$ on top of $T$ is again totally unimodular. Then there exist vectors $y^1,\dots,y^n\in\mathbb Z^n$ and integers $\lambda_1,\dots,\lambda_n\in\mathbb Z_{\ge 0}$ such that
--
--   $$
--   y-x_0=\sum_{i=1}^{n}\lambda_i\,y^i
--   $$
--
--   and the following hold:
--
--   1. $y^1,\dots,y^n$ are elementary with respect to $T$;
--   2. for all $\mu_1,\dots,\mu_n\in\mathbb Z_{\ge0}$ with $\mu_i\le\lambda_i$ for every $i\in[n]$, the vector $\tilde y:=x_0+\sum_{i=1}^{n}\mu_i\,y^i$ satisfies $T\tilde y\le b$.
--
--   The statement says that the difference of two integral solutions of a totally unimodular system splits into at most $n$ elementary directions, which can be followed independently and partially without leaving the polyhedron $\{x : Tx\le b\}$. The milestone `CongruencyTU.lemma_7` additionally asks for a strongly polynomial algorithm computing such a decomposition; the present theorem isolates the mathematical content, so that arguments which only need the existence of the decomposition can import it.
--
--   **Formalization Note** Elementarity is `IsElementary` from `Def_CongruencyTU_Appendable`, where TU-appendability of $d$ is total unimodularity of the stacked matrix $(d^\top; T)$. The index set $[n]$ is `Fin n`, the multiplicities $\lambda_i$ are natural numbers, and unused slots may carry the zero vector with $\lambda_i=0$.
-- source:
--   Nägele, Santiago, Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, arXiv:2109.03148v3 [math.OC] (preprint, 25 Apr 2023), https://arxiv.org/abs/2109.03148v3, p.5 (PDF p.6), Lemma 7 (statement without the strongly-polynomial-time claim)

import Mathlib
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable

open Matrix

namespace CongruencyTU

/-- **Lemma 7 (Decomposition lemma), existence form** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond the Bimodular Case*, arXiv:2109.03148v3 (preprint), p.5, PDF p.6): for a totally unimodular `T`
and two solutions `x₀, y` of `T x ≤ b`, there are `y¹, …, yⁿ ∈ ℤⁿ` and `λ₁, …, λₙ ∈ ℤ_{≥0}` with
`y − x₀ = Σᵢ λᵢ yⁱ` such that (i) every `yⁱ` is elementary with respect to `T`, and (ii) for all
`0 ≤ μᵢ ≤ λᵢ` the vector `x₀ + Σᵢ μᵢ yⁱ` satisfies `T x ≤ b`.

**Formalization Note.** This is the statement of Lemma 7 without its running-time claim; the
algorithmic version (a strongly polynomial RAM program) is the milestone `CongruencyTU.lemma_7`.
`[n]` is `Fin n` and the multiplicities are natural numbers. -/
theorem lemma_7_existence {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)
    (x₀ y : Fin n → ℤ) (hT : T.IsTotallyUnimodular) (h₀ : T *ᵥ x₀ ≤ b) (hy : T *ᵥ y ≤ b) :
    ∃ (ys : Fin n → Fin n → ℤ) (lam : Fin n → ℕ),
      y - x₀ = ∑ i, (lam i : ℤ) • ys i ∧
      (∀ i, IsElementary T (ys i)) ∧
      ∀ μ : Fin n → ℕ, (∀ i, μ i ≤ lam i) → T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • ys i) ≤ b := by sorry

end CongruencyTU
