-- Prove2me | Theorems.hex_51.hex_a8.Thm_OnlineListLabeling_lemma11_randomDelete
-- name    : OnlineListLabeling.lemma11_randomDelete
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:36:39.79165+00:00
-- url     : https://prove2.me/theorems/51a8a395-9d4f-5783-8d22-4e2137109f17
-- title:
--   Lemma 11 — corrected canonical-endpoint deletion target
-- statement:
--   **False as stated in the paper.** For the stored-pivot recursive updater in §5.2, a uniform-rank deletion after a legal oblivious history can exceed the asserted expected per-edit bound.
--
--   **Corrected Lean target.** The declaration concerns the expected relabeling distance between two canonical endpoint layouts with shared priorities and a uniform deletion rank. The canonical-endpoint upper bound is an open proof target.
--
--   ### A costly random edit for the recursive updater
--
--   The following example uses $\varepsilon=1/2$, capacity $2N$, and the oblivious prefix consisting of $N$ increasing-rank insertions from empty. Here $N$ tends to infinity through powers of two. Let $L=\sqrt{\log_2 N}$ and $W=N/(4L)$. After the prefix, choose a uniformly random deletion rank, independently of the hash priorities. The same argument works for a uniformly random insertion rank.
--
--   At population $u$ the root candidate interval is centered at $u/2$ with radius $h(u)=u/(4\sqrt{\log_2 u})$. Consider the minimum-priority root item in the fixed band $[N/2-4W,N/2+2W]$. With probability bounded below by a positive constant its rank $s$ lies in $[N/2-W/8,N/2]$. The first time $t$ that $s$ is a root candidate satisfies $N-4W\le t\le N$ and $s-t/2=h(t)+O(1)=(1+o(1))W$. The candidate interval endpoints increase with $u$ in this range. Every root candidate set from this first appearance through the final edit lies in the fixed band, allowing a shift of one in the rank indices at that edit. Thus the root chooses $s$ and rebuilds at time $t$, then retains it. In the append-only prefix the left child with $s$ items consequently keeps the tree built at $t$.
--
--   Conditional on this root event, the final random edit is in the first $N/8$ ranks with probability bounded below by a positive constant. The root retains the same pivot, and this edit visits the stale left child. Its candidate radius at construction was
--   $$
--   H(t,s)=\frac{t/8-|s-t/2|}{\sqrt{\log_2 t}}.
--   $$
--   Its current radius just before the edit would be $H(N,s)$, with the same formula. Both radii are $\Theta(W)$. The imbalance term drops from $(1+o(1))W$ to at most $W/8$, so the radius increases by $\Omega(W/L)=\Omega(N/\log N)$. Replacing $t$ by $N$ in the denominator affects the difference by $o(W/L)$. The final edit changes the candidate endpoints in the old item order by only $O(1)$ beyond this increase.
--
--   Thus there is a strip of $\Omega(N/\log N)$ newly eligible items above the highest old candidate, each separated from it by $\Omega(N/\log N)$ ranks. The two candidate sets have union size $O(W)$. Independently of the root event, the depth-one minimum over this union lies in the strip with probability $\Omega(1/L)$. The stored pivot was taken from the old set. On this event the new pivot differs, and at least $\Omega(N/\log N)$ survivors must cross the midpoint of the left subarray. This bounds the relabeling cost from below even when only endpoint changes are charged.
--
--   Consequently the expected cost of this one uniform-rank edit after the fixed prefix is $\Omega(N/(\log N)^{3/2})$. With fixed positive spare fraction this exceeds $O(\log^{3/2}N)$. This calculation uses the stored-pivot comparison at visited nodes described in §5.2.
--
--   ### Formalization scope
--
--   For the path updater, the cost statement must quantify over an oblivious legal prefix and then sample a uniform next rank. The counterexample chooses the increasing-rank prefix, shares the depth-indexed priority permutations throughout the trace, and lower-bounds the **last** edit’s expected charge. The present canonical-endpoint target requires its own proof. A single-edit analysis with a fresh canonical pre-state is another possible target, with that precondition stated explicitly. For a repaired path updater, one can hold the reference occupancy fixed on a supported interval and prove the canonical invariant there. Transitions between reference occupancies require a separate analysis. [Paper, §§5.1–5.2](https://arxiv.org/pdf/2203.02763v3#page=9)
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 12, Lemma 11. https://arxiv.org/pdf/2203.02763v3#page=13

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem lemma11_randomDelete :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ), n₀ ≤ n + 1 →
        0 < ε → ε < 1 → (1 + ε) * ((n + 1 : ℕ) : ℝ) ≤ m →
          mean (zenoEditCost m n ε) ≤ C / ε * logThreeHalves (n + 1) := by sorry

end OnlineListLabeling
