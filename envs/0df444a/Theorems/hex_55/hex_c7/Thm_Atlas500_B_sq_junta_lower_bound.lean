-- Prove2me | Theorems.hex_55.hex_c7.Thm_Atlas500_B_sq_junta_lower_bound
-- name    : Atlas500.B.sq_junta_lower_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:55:10.761765+00:00
-- url     : https://prove2.me/theorems/55c7b52e-2dd5-58fe-bf74-2007dca6198e
-- title:
--   Statistical-query lower bound for learning $s$-juntas: $\binom{n}{s}\le q/\tau^2+1$
-- statement:
--   **Statistical-query lower bound for learning juntas.**
--
--   Work on the Boolean cube $\{0,1\}^n$ with the uniform distribution, and write $\mathbb E_x$ for the uniform average. A function $f:\{0,1\}^n\to\{0,1\}$ is an *$s$-junta* if there is a set $U$ of at most $s$ coordinates such that $f(x)$ depends only on $(x_i)_{i\in U}$.
--
--   A *deterministic adaptive statistical-query (SQ) learner* with $q$ queries consists of:
--
--   1. a query rule: given the answers $a_0,\dots,a_{k-1}\in\mathbb R$ received so far, it chooses a query function $\varphi_k:\{0,1\}^n\times\{0,1\}\to[-1,1]$;
--   2. an output rule: given all $q$ answers, it outputs a hypothesis $h:\{0,1\}^n\to\{0,1\}$.
--
--   The oracle has *tolerance* $\tau>0$. When the target is $f$, it may answer query $\varphi_k$ with any real $a_k$ satisfying
--   $$\bigl|a_k-\mathbb E_x\,\varphi_k(x,f(x))\bigr|\le\tau .$$
--
--   **Theorem.** Let $0<\tau$ and $\varepsilon<\tfrac14$. Suppose that for every $s$-junta $f$ and every sequence of $q$ answers satisfying the tolerance condition, the learner's hypothesis $h$ satisfies $\Pr_x[h(x)\neq f(x)]\le\varepsilon$. Then
--   $$\binom{n}{s}\;\le\;\frac{q}{\tau^{2}}+1 .$$
--
--   Equivalently, any SQ learner for $s$-juntas with tolerance $\tau$ and error below $1/4$ needs $q\ge\tau^{2}\bigl(\binom ns-1\bigr)$ queries. For $s=\log n$ and $\tau=1/\mathrm{poly}(n)$, this is $n^{\Omega(\log n)}$, so no polynomial-time SQ algorithm learns $\log n$-juntas. This is the Blum–Furst–Jackson–Kearns–Mansour–Rudich SQ-dimension lower bound, applied to the $\binom ns$ pairwise orthogonal parities on $s$ coordinates, all of which are $s$-juntas. It explains why the uniform-distribution junta and decision-tree learning problems (TCS6543, TCS7294) cannot be solved by statistical algorithms.
--
--   **Formalization Note.** The cube, junta predicate and uniform average are the TCS500 group B definitions `Cube`, `junta` and `dollars`. Answers are passed as a list $a$: the $k$-th query is `query (a.take k)` and the final hypothesis is `output a`. The learning requirement quantifies over every list of length $q$ consistent with the tolerance. This models an adversarial oracle.
-- source:
--   Lev Reyzin, Statistical Queries and Statistical Algorithms: Foundations and Applications, arXiv:2004.00557, Section 3.1.1, Definitions 2-3 (SQ oracle), Definition 11 (SQ-DIM), Theorem 12 (Blum, Furst, Jackson, Kearns, Mansour, Rudich, STOC 1994) and Section 3.1.2 Observation 16 (parities); proof technique of Szorenyi, ALT 2009. Stated here for the explicit family of s-parities (SQ-DIM >= C(n,s) under the uniform distribution) with the accuracy requirement made precise as error <= eps < 1/4.

import Mathlib
import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
open Atlas500.B

theorem Atlas500.B.sq_junta_lower_bound (n s q : ℕ) (τ ε : ℝ) (hτ : 0 < τ) (hε : ε < 1 / 4)
    (query : List ℝ → Cube n → Bool → ℝ) (hqb : ∀ a x y, |query a x y| ≤ 1)
    (output : List ℝ → Cube n → Bool)
    (hlearn : ∀ f : Cube n → Bool, junta n s f → ∀ a : List ℝ, a.length = q →
      (∀ k, k < q → |a.getD k 0 - dollars n (fun x => query (a.take k) x (f x))| ≤ τ) →
      dollars n (fun x => indicator (output a x ≠ f x)) ≤ ε) :
    (n.choose s : ℝ) ≤ q / τ ^ 2 + 1 := by sorry
