-- Prove2me | Theorems.hex_66.hex_c4.Thm_WeldedTreeLB_eq_97
-- name    : WeldedTreeLB.eq_97
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:42.66868+00:00
-- url     : https://prove2.me/theorems/66c4c91c-7536-5713-8dbb-aaa36af48856
-- title:
--   Eq. (97) — recorded entrance-exit paths are rare in H_{≤s}: ‖ΓΠ_{≤s}‖ = O(s²N^{−1/4})
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n\ge2$ and every $s\ge0$: $\|\Gamma\Pi_{\le s}\|\le C\,s^2N^{-1/4}$, where $\Gamma$ is the diagonal projector onto databases containing a recorded path between the two roots (all vertices labeled in $P$, all weld edges stored in the corresponding $W_c$).
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - encoding: |A,B⟩ normalized by ∑ w = 1 (eq. (65)), undefined when M(A,B) = ∅ → |A,B⟩ := 0 when M(A,B) = ∅; reason: the spans H_{≤t} are unchanged
--   - reading: |(A,B)| = |C(A,B)|, the number of vertices of the core forest (Definition 3.14) → the sum over length-n/2 prefixes p, on both sides, of #{u ∈ cl(A_p) : |u| ≥ min(|g_p|, n)}; reason: the minimal connected subtree of cl(A_p) containing a_p and the marks is exactly the set of prefixes extending a_p
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Eq. (97) (proof of Theorem 4.3), p. 26

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Eq. (97)** (Recorded paths in the color-word space; arXiv:2609.26712v1, proof of
Theorem 4.3, p. 26). There is an absolute constant `C` such that for every even `n ≥ 2` and every
`s ≥ 0`, `‖Γ Π_{≤s}‖ ≤ C s² N^{-1/4}`, `Γ` the diagonal projector onto databases containing a
recorded path between the two roots. -/
theorem eq_97 : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), Even n → 2 ≤ n → ∀ s : ℕ,
      ‖Gamma n * PiLe n s‖ ≤ C * (s : ℝ) ^ 2 / quarterN n := by sorry

end WeldedTreeLB
