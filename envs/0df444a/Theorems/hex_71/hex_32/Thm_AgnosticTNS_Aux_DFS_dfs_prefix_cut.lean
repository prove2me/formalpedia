-- Prove2me | Theorems.hex_71.hex_32.Thm_AgnosticTNS_Aux_DFS_dfs_prefix_cut
-- name    : AgnosticTNS.Aux.DFS.dfs_prefix_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:43:04.456207+00:00
-- url     : https://prove2.me/theorems/71320b9f-c83b-52d7-ae68-f2f154f1c580
-- title:
--   Depth-first orderings of trees have prefix cuts at most $(h+1)b$
-- statement:
--   This is the combinatorial claim of Remark 5.16: for a depth-first ordering of a rooted tree, every edge leaving a prefix of the ordering is incident to the current root-to-leaf search path, so prefix cuts are small.
--
--   Let $T$ be a tree on $[n]$ with root $\ell$, and write $\mathrm{dist}$ for the graph distance. For a vertex $u$ let
--   $$
--   T_u=\{\,w\in[n] : \mathrm{dist}(\ell,w)=\mathrm{dist}(\ell,u)+\mathrm{dist}(u,w)\,\}
--   $$
--   be the rooted subtree at $u$ (the descendants of $u$, including $u$), and call $v$ a child of $u$ if $\{u,v\}$ is an edge and $\mathrm{dist}(\ell,v)=\mathrm{dist}(\ell,u)+1$. Let $\pi:[n]\to\{0,\dots,n-1\}$ be a bijection assigning positions to vertices (the ordering $v_1,\dots,v_n$ with $v_{k+1}=\pi^{-1}(k)$). Assume:
--
--   1. (depth-first / preorder ordering) for every vertex $u$, the positions of the vertices of $T_u$ are exactly the interval $\{\pi(u),\pi(u)+1,\dots,\pi(u)+|T_u|-1\}$;
--   2. every vertex has at most $b$ children;
--   3. every vertex has depth at most $h$, i.e. $\mathrm{dist}(\ell,v)\le h$.
--
--   Then for every position $j$, the prefix $P_j=\{v : \pi(v)\le j\}$ satisfies
--   $$
--   |\mathrm{cut}_T(P_j)|\ \le\ (h+1)\,b .
--   $$
--
--   Every edge of the cut joins a vertex on the root-to-$\pi^{-1}(j)$ path to one of its children. For a balanced binary tree ($b=2$, $h=O(\log n)$) this gives prefix cuts of size $O(\log n)$, hence an MPS representation with bond dimension at most $\chi^{|\mathrm{cut}_T(P_j)|}=\chi^{O(\log n)}$, which is the comparison drawn in Remark 5.16.
--
--   **Formalization Note** Positions are elements of `Fin n` (0-based) given by a permutation `π`; hypothesis 1 is stated as an equivalence $w\in T_u \iff \pi(u)\le\pi(w)<\pi(u)+|T_u|$, which characterises depth-first (preorder) orderings. `cut` is the platform definition of Eq. (2.1).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.16 (Comparison with conversion to an MPS), p.47

import Mathlib
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut

namespace AgnosticTNS.Aux.DFS

theorem dfs_prefix_cut {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : Fin n)
    (π : Equiv.Perm (Fin n)) (b h : ℕ)
    (hdfs : ∀ u w : Fin n, T.dist ℓ w = T.dist ℓ u + T.dist u w ↔
      (π u ≤ π w ∧ (π w : ℕ) < (π u : ℕ) +
        (Finset.univ.filter fun x => T.dist ℓ x = T.dist ℓ u + T.dist u x).card))
    (hb : ∀ u : Fin n,
      (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card ≤ b)
    (hh : ∀ v : Fin n, T.dist ℓ v ≤ h) :
    ∀ j : Fin n, (cut T (Finset.univ.filter fun v => π v ≤ j)).card ≤ (h + 1) * b := by sorry

end AgnosticTNS.Aux.DFS
