-- Prove2me | Theorems.hex_74.hex_e1.Thm_CollectiveTreeExploration_Async_P32_delete_mono
-- name    : CollectiveTreeExploration.Async.P32.delete_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:40.752048+00:00
-- url     : https://prove2.me/theorems/74e1fd4e-2c71-5af0-9788-f9ecf11c602e
-- title:
--   Deletions increase every surviving fractional leaf mass
-- statement:
--   Fix $k\ge 2$ and let $T$ be a tree of the continuous tree-mining game (finite rooted tree, positive edge lengths $d_u$, every non-root internal vertex with at least two children). For a tree $T$ write $y(T)$ for the fractional minimizer of the multiscale power regularizer
--
--   $$\Phi_T(y)=\sum_{u\neq r} d_u\, y_u^{p},\qquad p=1+\varepsilon,\ \varepsilon=\frac{\log(4/3)}{\log(2k)},$$
--
--   over nonnegative leaf configurations of total mass $k$ (with $y_u$ the mass at or below $u$).
--
--   Let $l\neq r$ be a leaf of $T$ such that some other leaf survives, and let $T'$ be the tree obtained by deleting the leaf edge $(p_l,l)$ and, if the parent $p_l$ is not the root and is left with a single child $c$, suppressing $p_l$ (the edges $(p_{p_l},p_l)$ and $(p_l,c)$ merge into one edge of length $d_{p_l}+d_c$). Then for every leaf $\ell$ of $T'$,
--
--   $$y_\ell(T)\le y_\ell(T').$$
--
--   This monotonicity is the step of the proof of Proposition 3.2 showing that deletions preserve the lower bound $y_\ell\ge 1/2$ of invariant (I); it reflects that a deletion acts as an infinite elongation of the deleted edge.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, proof of Proposition 3.2, Appendix A (p.15): 'Deletions increase every surviving fractional leaf mass'; see also §3.4 (deletion as infinite elongation)

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer

namespace CollectiveTreeExploration.Async.P32

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- Deletions increase every surviving fractional leaf mass (proof of Proposition 3.2, Appendix A,
p.15; §3.4): when a non-root leaf `l` of a game tree is deleted (another leaf survives), the
fractional minimizer of the tree after the deletion (and suppression) dominates the fractional
minimizer before the deletion at every surviving leaf. -/
theorem delete_mono (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) :
    ∀ ℓ ∈ (T.delete l).leaves, T.fracMin k ℓ ≤ (T.delete l).fracMin k ℓ := by sorry

end CollectiveTreeExploration.Async.P32
