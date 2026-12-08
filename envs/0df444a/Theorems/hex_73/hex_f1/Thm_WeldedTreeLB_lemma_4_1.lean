-- Prove2me | Theorems.hex_73.hex_f1.Thm_WeldedTreeLB_lemma_4_1
-- name    : WeldedTreeLB.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:46.760848+00:00
-- url     : https://prove2.me/theorems/73f146e0-0c28-54a3-825e-a1352a7afb49
-- title:
--   Lemma 4.1 — subspace preservation by the protected sanitized compression (80), (81)
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n\ge2$ and every $t\ge0$, with $d=n/2+1$ and $T=t+d$, uniformly in the query registers (operator norm on the query registers $(x,c,z)$ and the database): $\|\Pi^\perp_{\le T}\widehat{\mathrm{wC}}^\dagger\Pi_{\le t}\|\le C\,T^2N^{-1/4}$ and $\|\Pi^\perp_{\le T}\widehat{\mathrm{wC}}\Pi_{\le t}\|\le C\,T^2N^{-1/4}$.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - encoding: |A,B⟩ normalized by ∑ w = 1 (eq. (65)), undefined when M(A,B) = ∅ → |A,B⟩ := 0 when M(A,B) = ∅; reason: the spans H_{≤t} are unchanged
--   - reading: |(A,B)| = |C(A,B)|, the number of vertices of the core forest (Definition 3.14) → the sum over length-n/2 prefixes p, on both sides, of #{u ∈ cl(A_p) : |u| ≥ min(|g_p|, n)}; reason: the minimal connected subtree of cl(A_p) containing a_p and the marks is exactly the set of prefixes extending a_p
--   - reading: wĈ, sanitized weld compression whose non-⊥ vector excludes opposite endpoints already labeled in P (p. 20) → the restricted compression C^S of Lemma 2.4 with S = eligible opposite leaves unlabeled in P, sanitized with Π_x as in Lemma 2.4; when no such partner is left, the block is fixed; reason: the source does not treat the exhausted case, which needs K_c − |W_c| unlabeled-partner exhaustion far outside the lemma's regime
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 4.1, p. 20

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Lemma 4.1** (Subspace preservation; arXiv:2609.26712v1, Lemma 4.1, p. 20, eqs. (80), (81)).
There is an absolute constant `C` such that for every even `n ≥ 2` and every `t ≥ 0`, with
`d = n/2 + 1` and `T = t + d`, uniformly in the query registers:
`‖Π^⊥_{≤T} wĈ† Π_{≤t}‖ ≤ C T² N^{-1/4}` and `‖Π^⊥_{≤T} wĈ Π_{≤t}‖ ≤ C T² N^{-1/4}`, where `wĈ` is
the protected sanitized welded compression. -/
theorem lemma_4_1 : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), Even n → 2 ≤ n → ∀ t : ℕ,
      ‖onDb (R := WQ n) (1 - PiLe n (t + (n / 2 + 1))) * dag wChat * onDb (PiLe n t)‖ ≤
          C * ((t + (n / 2 + 1) : ℕ) : ℝ) ^ 2 / quarterN n ∧
      ‖onDb (R := WQ n) (1 - PiLe n (t + (n / 2 + 1))) * wChat * onDb (PiLe n t)‖ ≤
          C * ((t + (n / 2 + 1) : ℕ) : ℝ) ^ 2 / quarterN n := by sorry

end WeldedTreeLB
