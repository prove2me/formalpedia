-- Prove2me | Theorems.hex_aa.hex_47.Thm_FullHolant_Supplement_lemma_F_9_4_factor_survival
-- name    : FullHolant.Supplement.lemma_F_9_4_factor_survival
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:31.889524+00:00
-- url     : https://prove2.me/theorems/aa474be6-0966-5769-82fe-7b1520151e88
-- title:
--   Lemma F.9.4 (proof, Eq. (F.39)) — if a pair contraction of an anti-diagonal matching product is an $X$-matching product, every factor avoiding the pair is proportional to $X$
-- statement:
--   Let $\sigma$ be a perfect matching of the variables $\{0,\dots,n-1\}$ (a fixed-point-free involution), and let
--   $$F(x)=\prod_{u<\sigma(u)}B_u\bigl(x_u,x_{\sigma(u)}\bigr)$$
--   be a product of nonsingular anti-diagonal binaries: $B_u(\alpha,\alpha)=0$ and $B_u(\alpha,\bar\alpha)\ne0$. Fix two distinct variables $i\ne j$, and let
--   $$(\partial_{ij}F)(x)=\sum_{\alpha\in\{0,1\}}F\bigl(x_{i\leftarrow\alpha,\ j\leftarrow\bar\alpha}\bigr)$$
--   be their contraction by an $X$ edge. Suppose this contraction is a nonzero multiple of an $X$-matching product on the remaining variables. That is, for some $\lambda\ne0$ and some perfect matching $\tau$ of $\{0,\dots,n-1\}\setminus\{i,j\}$ (an involution fixing exactly $i$ and $j$),
--   $$(\partial_{ij}F)(x)=\lambda\prod_{u<\tau(u)}\bigl[x_u\ne x_{\tau(u)}\bigr]\qquad\text{for all }x .$$
--   Then every factor of $F$ whose pair avoids $\{i,j\}$ is proportional to $X$: if $u<\sigma(u)$ and $u,\sigma(u)\notin\{i,j\}$, then
--   $$B_u(0,1)=B_u(1,0).$$
--
--   This is the survival step (F.39) in the proof of Lemma F.9.4. Contracting a pair $r$ disjoint from a factor's variables leaves that factor in the double contraction $\partial_e\partial_rF=\partial_r\partial_eF$. When the result is an $X$-matching product, uniqueness of the factorization makes the surviving factor proportional to $X$. The same step drives the normalizations in Lemma F.9.5.
--
--   **Formalization Note.** Matchings are involutions $\sigma,\tau$ on `Fin n`; $\tau$ fixes $i,j$ and moves every other variable. Products run over the representatives $u<\sigma(u)$, respectively $u<\tau(u)$. The $X$ factor $[x_u\ne x_{\tau(u)}]$ is written as an `if`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.4, Eq. (F.39) ('A factor whose variables avoid r survives in this double contraction, so uniqueness of irreducible factorization makes it proportional to X.'), p.F-60 (PDF p.79).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_9_4_factor_survival {n : ℕ} (σ τ : Fin n → Fin n) (hσ : ∀ u, σ (σ u) = u) (hσ' : ∀ u, σ u ≠ u)
    (B : Fin n → Bool → Bool → ℂ) (hB0 : ∀ u α, B u α α = 0) (hB1 : ∀ u α, B u α (!α) ≠ 0)
    (i j : Fin n) (hij : i ≠ j)
    (hτ : ∀ u, τ (τ u) = u) (hτi : τ i = i) (hτj : τ j = j)
    (hτ' : ∀ u, u ≠ i → u ≠ j → τ u ≠ u)
    (lam : ℂ) (hlam : lam ≠ 0)
    (hcon : ∀ x : Fin n → Bool,
      ∑ α : Bool, ∏ u ∈ univ.filter (fun u => u < σ u),
          B u (Function.update (Function.update x i α) j (!α) u)
            (Function.update (Function.update x i α) j (!α) (σ u)) =
        lam * ∏ u ∈ univ.filter (fun u => u < τ u), (if x u ≠ x (τ u) then (1 : ℂ) else 0)) :
    ∀ u, u < σ u → u ≠ i → u ≠ j → σ u ≠ i → σ u ≠ j → B u false true = B u true false := by sorry

end FullHolant.Supplement
