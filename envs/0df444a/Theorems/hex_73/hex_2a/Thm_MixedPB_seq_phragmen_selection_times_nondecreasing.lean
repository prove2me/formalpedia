-- Prove2me | Theorems.hex_73.hex_2a.Thm_MixedPB_seq_phragmen_selection_times_nondecreasing
-- name    : MixedPB.seq_phragmen_selection_times_nondecreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:53:58.654411+00:00
-- url     : https://prove2.me/theorems/732ae87c-d28f-5edd-9112-8d884e0d874f
-- title:
--   Sequential Phragmén: selection times are nondecreasing
-- statement:
--   In the adapted Sequential Phragmén rule (Appendix E), the times at which projects are selected never decrease.
--
--   Let $(\ell_i)_{i\in N}$ be the current voter loads, which may come from pre-allocation, and let $U$ be the set of candidate projects. Suppose project $p$ is selected at time $t$. That is, $p$ becomes affordable at time $t$,
--
--   $$
--   \sum_{i\in N_p}\max(0,\,t-\ell_i)=c(p),
--   $$
--
--   and no project of $U$ is affordable at any earlier time: for every $q\in U$ and every $s<t$,
--
--   $$
--   \sum_{i\in N_q}\max(0,\,s-\ell_i)<c(q).
--   $$
--
--   Update the loads as the rule does: $\ell'_i=\max(\ell_i,t)$ for $i\in N_p$ and $\ell'_i=\ell_i$ otherwise. If some $q\in U$ becomes affordable under the new loads at time $t'$, i.e.
--
--   $$
--   \sum_{i\in N_q}\max(0,\,t'-\ell'_i)=c(q),
--   $$
--
--   then $t\le t'$.
--
--   So the times $t_1\le t_2\le\cdots$ at which the adapted rule selects projects form a nondecreasing sequence, as in the original Sequential Phragmén. The adapted affordability condition, which counts only voters whose load is below the current time, preserves this.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén' (minimum t with sum_{i in N_p} max(0, b_i - l_i) = c(p); loads of paying voters updated to t)

import Theorems.hex_5f.hex_03.Thm_MixedPB_seq_phragmen_load_update_adds_cost

open MixedPB

namespace MixedPB

theorem seq_phragmen_selection_times_nondecreasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ)
    (ht : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p)
    (U : Finset P)
    (hmin : ∀ q ∈ U, ∀ s < t, ∑ i ∈ supporters I q, max 0 (s - ℓ i) < I.cost q)
    (q : P) (hq : q ∈ U) (t' : ℝ)
    (ht' : ∑ i ∈ supporters I q,
        max 0 (t' - (if i ∈ supporters I p then max (ℓ i) t else ℓ i)) = I.cost q) :
    t ≤ t' := by sorry

end MixedPB
