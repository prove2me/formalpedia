-- Prove2me | Theorems.hex_7a.hex_6e.Thm_AgnosticTNS_Aux_B656_rooted_children_bound
-- name    : AgnosticTNS.Aux.B656.rooted_children_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:25:06.632134+00:00
-- url     : https://prove2.me/theorems/7a6e2ef1-517d-5d2b-aa72-479664da5381
-- title:
--   Rooting at a leaf: $b_{\hat T}+1\le\max\{2,\Delta(\hat T)\}$ (Eq. 6.56)
-- statement:
--   This is Eq. (6.56) in the proof of Theorem 6.18: the rooting convention of Algorithm 6 bounds the number of children by the maximum degree.
--
--   Let $\hat T$ be a tree on $m$ vertices whose degrees are all at most $\Delta$, rooted at a vertex $\ell$ of degree at most $1$ (as in Algorithm 6). For a vertex $u$, let $\mathrm{ch}(u)=\{v: v\sim u,\ \mathrm{dist}(\ell,v)=\mathrm{dist}(\ell,u)+1\}$ be its children, and let $b_{\hat T}=\max_u|\mathrm{ch}(u)|$. Then
--
--   $$
--   b_{\hat T}+1\ \le\ \max\{2,\Delta\},
--   $$
--
--   and if $m\ge3$ then $b_{\hat T}+1\le\Delta$.
--
--   Every non-root vertex has a parent that is not one of its children, so it has at most $\Delta-1$ children; the root has at most one. Together with (6.55), this bound yields the simplified copy bounds (6.50) and (6.51).
--
--   **Formalization Note** Vertices are `Fin m`; $\Delta$ is any upper bound on the degrees (e.g. the maximum degree). The statement is given for every vertex $u$, which is equivalent to the bound on $b_{\hat T}$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 6.18, proof, Eq. (6.56), p.61

import Mathlib
open Classical

namespace AgnosticTNS.Aux.B656

theorem rooted_children_bound {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ℓ : Fin m) (Δ : ℕ)
    (hΔ : ∀ v, T.degree v ≤ Δ) (hℓ : T.degree ℓ ≤ 1) :
    (∀ u, (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card + 1 ≤
      max 2 Δ) ∧
    (3 ≤ m → ∀ u, (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card + 1 ≤
      Δ) := by sorry

end AgnosticTNS.Aux.B656
