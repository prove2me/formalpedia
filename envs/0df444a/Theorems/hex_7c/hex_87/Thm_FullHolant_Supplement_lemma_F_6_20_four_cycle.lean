-- Prove2me | Theorems.hex_7c.hex_87.Thm_FullHolant_Supplement_lemma_F_6_20_four_cycle
-- name    : FullHolant.Supplement.lemma_F_6_20_four_cycle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:58:02.00568+00:00
-- url     : https://prove2.me/theorems/7c87f634-02f4-563f-ab21-6891b120008c
-- title:
--   Lemma F.6.20 (proof) — two perfect matchings whose union has $k-1$ components differ on exactly four variables
-- statement:
--   This is the step "Here $b=k-1$, so exactly one component is a four-cycle and all other edges coincide" in the proof of Lemma F.6.20 (Three matching products on a line).
--
--   Let $\sigma,\tau$ be two perfect matchings of the variable set $[m]$, written as fixed-point-free involutions, and let $G$ be the graph on $[m]$ whose edges are those of $\sigma$ and of $\tau$. The union of two perfect matchings is a disjoint union of alternating even cycles, with a common edge counted as a two-cycle. Let $b$ be the number of connected components of $G$. If
--   $$b=k-1,\qquad k=\tfrac m2,$$
--   then the two matchings differ on exactly four variables:
--   $$\#\{u\in[m]:\ \sigma(u)\ne\tau(u)\}=4.$$
--   Equivalently, exactly one component of $G$ is a four-cycle, and every other component is an edge common to both matchings.
--
--   In the proof of Lemma F.6.20, the pairwise intersection of two of the three matching cosets is a hyperplane of each. By [lemma_F_6_20_component_dimension](p2m:theorem/f3dd024b-01bf-5ee7-af92-5ea67ae837b3), its dimension is the number $b$ of components of the union of the matchings, which forces $b=k-1$. The present lemma then shows that the two matchings differ only on four variables, where the three different pairings occur.
--
--   **Formalization Note.** The graph is any `SimpleGraph` on `Fin m` whose adjacency is $u\ne v$ and ($v=\sigma(u)$ or $v=\tau(u)$). The hypothesis $b=k-1$ is stated as $2(b+1)=m$, with $b$ = `Nat.card G.ConnectedComponent`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('The union of two perfect matchings is a disjoint union of alternating even cycles, counting a common edge as a two-cycle. If there are k = m/2 edges and b components, the intersection of their translation spaces has dimension b. Here b = k - 1, so exactly one component is a four-cycle and all other edges coincide.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_20_four_cycle {m : ℕ} (σ τ : Fin m → Fin m) (hσ : ∀ u, σ (σ u) = u) (hτ : ∀ u, τ (τ u) = u)
    (hσf : ∀ u, σ u ≠ u) (hτf : ∀ u, τ u ≠ u)
    (G : SimpleGraph (Fin m)) (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (v = σ u ∨ v = τ u))
    (hb : 2 * (Nat.card G.ConnectedComponent + 1) = m) :
    (univ.filter (fun u => σ u ≠ τ u)).card = 4 := by sorry

end FullHolant.Supplement
