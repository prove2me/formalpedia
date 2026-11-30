-- Prove2me | Theorems.hex_ca.hex_a4.Thm_FullHolant_Supplement_lemma_F_6_22_matching_closure
-- name    : FullHolant.Supplement.lemma_F_6_22_matching_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:34:40.485528+00:00
-- url     : https://prove2.me/theorems/caa4d444-764a-521f-a069-dad337bb9984
-- title:
--   Closing two variables of an $X$-matching product deletes an edge or splices two edges (Lemma F.6.22 / Equation (F.42))
-- statement:
--   Let $\sigma$ be a perfect matching of $[n]$, given as a fixed-point-free involution, and let
--   $$G_\sigma(x)=\prod_{\{u,\sigma(u)\}}[x_u\ne x_{\sigma(u)}]$$
--   be the $X$-matching product on $\sigma$, a product of $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ factors. For distinct variables $a\ne e$, close $a,e$ with an $X$-edge:
--   $$(\partial_{ae}G_\sigma)(x)=G_\sigma(x_{a\leftarrow0,\,e\leftarrow1})+G_\sigma(x_{a\leftarrow1,\,e\leftarrow0}).$$
--   Define $\tau$ on the residual variables $[n]\setminus\{a,e\}$ by
--   $$\tau(u)=\begin{cases}\sigma(e),&\sigma(u)=a,\\\sigma(a),&\sigma(u)=e,\\\sigma(u),&\text{otherwise}.\end{cases}$$
--   Then:
--
--   1. **(residual matching)** $\tau$ is a fixed-point-free involution of $[n]\setminus\{a,e\}$;
--   2. **(closure formula)** for every string $x$,
--   $$(\partial_{ae}G_\sigma)(x)=c\prod_{\{u,\tau(u)\}}[x_u\ne x_{\tau(u)}],\qquad c=\begin{cases}2,&\sigma(a)=e,\\1,&\sigma(a)\ne e.\end{cases}$$
--
--   In words: if $\{a,e\}$ is a matching edge, closing it deletes that edge. Otherwise the two edges through $a$ and $e$ are spliced into the single edge $\{\sigma(a),\sigma(e)\}$, and every other edge is retained. In either case the scalar is nonzero. This is the bookkeeping used in Proposition F.6.21 and Lemma F.6.22 (closing variables of a fixed matching deletes an edge or merges two edges), and it is the operation $\kappa_r(P_e)$ in Equation (F.42) of Lemma F.9.9.
--
--   **Formalization Note.** The matching is an `Equiv.Perm (Fin n)` with no fixed points and $\sigma\circ\sigma=\mathrm{id}$. The $X$-matching product is the indicator that $x_u\ne x_{\sigma(u)}$ for every $u$. The residual involution $\tau$ is a function on `Fin n` specified by the displayed cases; it is only used on $u\notin\{a,e\}$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.21 ('closing variables of a fixed matching deletes an edge or merges two edges, independently of the phase'), p.F-45 (PDF p.63); proof of Lemma F.6.22 (closing a, e makes the block through i, j equal to {i, j, b, M_U(e)}), pp.F-45–F-46 (PDF pp.63–64); proof of Lemma F.9.9 ('let κ_r(P_e) be the two-edge matching left after contracting r in the X-matching product on P_e: delete r when r ∈ P_e, and otherwise splice the mates of the two ends of r and retain the untouched edge. Both operations are nonzero for X factors.'), Equation (F.42), p.F-64 (PDF p.82).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_22_matching_closure {n : ℕ} (σ : Equiv.Perm (Fin n)) (hfix : ∀ u, σ u ≠ u)
    (hinv : ∀ u, σ (σ u) = u) (a e : Fin n) (hae : a ≠ e) (τ : Fin n → Fin n)
    (hτ : ∀ u, τ u = if σ u = a then σ e else if σ u = e then σ a else σ u) :
    (∀ u, u ≠ a → u ≠ e → τ u ≠ a ∧ τ u ≠ e ∧ τ u ≠ u ∧ τ (τ u) = u) ∧
    (∀ x : Fin n → Bool,
      ((if ∀ u, Function.update (Function.update x a false) e true u ≠
            Function.update (Function.update x a false) e true (σ u) then (1 : ℂ) else 0) +
        (if ∀ u, Function.update (Function.update x a true) e false u ≠
            Function.update (Function.update x a true) e false (σ u) then (1 : ℂ) else 0)) =
      (if σ a = e then 2 else 1) *
        (if ∀ u, u ≠ a → u ≠ e → x u ≠ x (τ u) then 1 else 0)) := by sorry

end FullHolant.Supplement
