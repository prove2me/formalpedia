-- Prove2me | Theorems.hex_4d.hex_3c.Thm_MultilinearMap_deg_eval_poly_of_quadratic_relation
-- name    : MultilinearMap.deg_eval_poly_of_quadratic_relation
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:23:09.202766+00:00
-- url     : https://prove2.me/theorems/4d3cdb9b-685f-5da8-8559-988dcc7e14da
-- title:
--   Degrees from a quadratic relation: deg(n a + b) is a polynomial in n of degree at most 2g, and deg n = n^(2g) (algebraic core for abelian varieties)
-- statement:
--   Let $M$ be an abelian group, $g \ge 0$ an integer, and $I : M^g \to \mathbb{Z}$ a $\mathbb{Z}$-multilinear form (think of the intersection form $(D_1 \cdots D_g)$ on divisor classes of an abelian variety $A$ of dimension $g$). Write $(x^g) = I(x, \dots, x)$. Call $u \in M$ *numerically trivial* if $I(w_1, \dots, w_{i-1}, u, w_{i+1}, \dots, w_g) = 0$ for every $w \in M^g$ and every slot $i$, and write $x \equiv y$ if $x - y$ is numerically trivial. Let $R$ be a ring (think $R = \mathrm{End}(A)$), $c : R \to M$ a map (think $c(a) = a^{*}D$ for a fixed divisor $D$, so $D = c(1)$) and $\deg : R \to \mathbb{N}$ a function (the degree of an endomorphism, $0$ if it is not an isogeny). Assume
--
--   1. $(c(1)^g) \ne 0$;
--   2. (projection formula) $(c(a)^g) = \deg(a)\,(c(1)^g)$ for every $a \in R$;
--   3. (quadratic relation) for all $a, b \in R$ there is $e = e(a, b) \in M$ such that $c(n a + b) \equiv n^2 c(a) + n\,e + c(b)$ for every $n \in \mathbb{Z}$;
--   4. $c(0) \equiv 0$.
--
--   Then:
--
--   (a) for all $a, b \in R$ there is a polynomial $P \in \mathbb{Q}[X]$ of degree at most $2g$ with $\deg(n a + b) = P(n)$ for every $n \in \mathbb{Z}$;
--
--   (b) $\deg(n) = n^{2g}$ for every $n \in \mathbb{N}$.
--
--   Example: $g = 1$, $M = R = \mathbb{Z}$, $I = \mathrm{id}$, $c(a) = \deg(a) = a^2$ satisfies 1-4 with $e(a, b) = 2ab$.
--
--   Role: for an abelian variety $A$ of dimension $g$ and an ample symmetric divisor $D$, hypotheses 1-4 come from ampleness, the projection formula $((a^{*}D)^g) = \deg(a)\,(D^g)$ and the theorem of the cube; the conclusions are the classical facts that $\deg(n\alpha + \beta)$ is a polynomial in $n$ of degree at most $2g$ and $\deg n_A = n^{2g}$, which give the characteristic polynomial of an endomorphism.
--
--   **Formalization Note**: $I$ is `MultilinearMap ℤ (fun _ : Fin g => M) ℤ` and $(x^g)$ is `I (fun _ => x)`. Numerical triviality of $u$ is `∀ (w : Fin g → M) (i : Fin g), I (Function.update w i u) = 0`, written inline in hypotheses 3 and 4. The integer $n$ acts on $R$ through the cast `(n : R)` and on $M$ by `ℤ`-scalar multiplication `n • x`. In (a) the degree is cast to `ℚ`, the polynomial is `P : Polynomial ℚ` with `P.natDegree ≤ 2 * g`, evaluated at `(n : ℚ)`. Hypothesis 4 is only needed for (b).
-- source:
--   D. Mumford, Abelian Varieties (1970), Section 19 (the degree is a polynomial function of degree 2g on End(X)); J. S. Milne, Abelian Varieties (course notes), Chapter I (deg n_A = n^(2g) via intersection numbers and the theorem of the cube); algebraic core in hypothesis form

import Mathlib

set_option autoImplicit false

theorem MultilinearMap.deg_eval_poly_of_quadratic_relation
    {M : Type*} [AddCommGroup M] {g : ℕ} (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)
    {R : Type*} [Ring R] (c : R → M) (deg : R → ℕ)
    (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a : R, I (fun _ => c a) = (deg a : ℤ) * I (fun _ => c 1))
    (hquad : ∀ a b : R, ∃ e : M, ∀ (n : ℤ) (w : Fin g → M) (i : Fin g),
      I (Function.update w i (c ((n : R) * a + b) - (n ^ 2 • c a + n • e + c b))) = 0)
    (hzero : ∀ (w : Fin g → M) (i : Fin g), I (Function.update w i (c 0)) = 0) :
    (∀ a b : R, ∃ P : Polynomial ℚ, P.natDegree ≤ 2 * g ∧
      ∀ n : ℤ, (deg ((n : R) * a + b) : ℚ) = P.eval (n : ℚ)) ∧
    ∀ n : ℕ, deg (n : R) = n ^ (2 * g) := by
  sorry
