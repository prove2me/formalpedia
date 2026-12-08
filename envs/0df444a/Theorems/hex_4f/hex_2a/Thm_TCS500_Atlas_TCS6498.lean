-- Prove2me | Theorems.hex_4f.hex_2a.Thm_TCS500_Atlas_TCS6498
-- name    : TCS500.Atlas.TCS6498
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:17.519987+00:00
-- url     : https://prove2.me/theorems/4f2a6a1a-54c6-539e-a29f-ae83c3c6dc7f
-- title:
--   Dynamic optimality conjecture (TCS-6498)
-- statement:
--   Fix n ordered keys and an access sequence X. In the root-BST model, an access is served by rotations until its key is at the root; its cost is one plus the number of rotations. Let $\operatorname{OPT}(X)$ minimize total cost over offline executions, allowing an optimal initial tree. Is there a universal constant C such that, for every initial splay tree $T_{0}$ and every X, $\mathrm{cost}_{\mathrm{splay}}(X;T_0)\le C(\mathrm{OPT}(X)+n)$? The additive term allows an arbitrary initial configuration.
--
--   Keys are $[n]=\{1,\ldots ,n\}, n\ge 1$, ordered by their integer values. A binary search tree has one node per key, every key in a left subtree smaller than its root and every key in a right subtree larger. A rotation on a parent-child edge exchanges those two nodes while reattaching the intermediate subtree so that the order is preserved. To splay a requested key x, repeatedly apply the following bottom-up rule until x is root. If its parent is root, rotate the edge from x to its parent (zig). Otherwise let p be its parent and g its grandparent. If x and p are both left children or both right children, first rotate p above g and then x above p (zig-zig). Otherwise rotate x above p and then x above g (zig-zag). Each access costs one plus its number of rotations. The tree after the access is the initial tree for the next access. For a finite sequence $X\in [n]*, \operatorname{cost}_{\mathrm{splay}}(X;T_{0})$ is the sum of these costs starting from $T_{0}$. A comparator execution may start with any tree, knows X in full, and serves each request by any finite sequence of parent-child rotations anywhere in the current tree whose final root is the requested key. Its cost is the same one-plus-rotations sum. $\operatorname{OPT}(X)$ is the minimum cost over all such initial trees and executions; it is zero for the empty sequence. There are no insertions, deletions or additional node operations. This root-BST cost convention is the one used in the saved source, with the additive n term accounting for the initial tree.
--
--   Prove that one finite constant C bounds $\operatorname{cost}_{\mathrm{splay}}(X;T_{0})/(\operatorname{OPT}(X)+n)$ for all n, all initial trees $T_{0}$ and all finite access sequences X, or prove that this ratio is unbounded over those inputs. A counterexample to a particular proposed value of C alone does not refute the universal-constant claim.
-- source:
--   TCS-6498, Dynamic optimality conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6498. Petr Chmel; Bernhard Haeupler; Richard Hladík; Michal Koucký; Antti Roeyskoe; Václav Rozhoň; Ondřej Sladký; Robert E. Tarjan Splay trees are almost dynamically optimal, §2.1; Theorem 1; Appendix B https://arxiv.org/abs/2607.18498. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Splay.lean (TCS500.Full.D.splayOptimal).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS6498 :
    TCS500.Full.D.splayOptimal := by sorry
