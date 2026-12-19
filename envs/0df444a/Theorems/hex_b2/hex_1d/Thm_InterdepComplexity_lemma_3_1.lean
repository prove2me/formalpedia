-- Prove2me | Theorems.hex_b2.hex_1d.Thm_InterdepComplexity_lemma_3_1
-- name    : InterdepComplexity.lemma_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:00:08.577653+00:00
-- url     : https://prove2.me/theorems/b21df78a-1632-53cd-b241-afc3f3716c21
-- title:
--   Lemma 3.1 — binary search reduces Det to $O(\log N)$ Det$_\gamma$ queries
-- statement:
--   This is Lemma 3.1, the binary-search reduction of the optimization problem Det to Det$_\gamma$ queries.
--
--   Let $n,k\ge1$, let $\rho_i(s)$ be the ratios of agent $i$ at signal profile $s\in[k]^n$, and let $\sigma$ be the signal orders. Write
--
--   $$
--   R^*_D=\min_{x\in TD(\sigma)} R(\rho,x)
--   $$
--
--   for the optimal deterministic approximation ratio. Let $Q$ be an oracle that answers the Det$_\gamma$ query, i.e. $Q(\gamma)$ is true exactly when $R^*_D\le\gamma$.
--
--   Run binary search with $Q$ over the list $\Gamma$ of the distinct values $1/\rho_i(s)$, sorted increasingly. Then:
--
--   1. the search returns exactly $R^*_D$;
--   2. it calls $Q$ at most
--
--   $$
--   \lceil \log_2 (n k^n)\rceil
--   $$
--
--   times, which is $O(\log N)$ for the input size $N=nk^nb$;
--   3. the returned value is attained: $R(\rho,x)=R^*_D$ for some deterministic truthful allocation $x\in TD(\sigma)$.
--
--   Hence, if all Det$_\gamma$ queries can be answered in time $g(N)$, the optimization problem Det is solved with $O(\log N)$ such answers, i.e. in time $O(g(N)\log N)$.
--
--   **Formalization Note.** The binary search and its call counter are the published definitions `bsIdx`, `bsearch`, and `detCandidates`; the number of oracle calls is the second component of `bsearch`. The proof combines the candidate property ($R^*_D=1/\rho_i(s)$ for some $i,s$, from `lemma_3_1_candidates`) with the monotonicity of the query answers along the sorted list.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 3.1 and its proof, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_cd.hex_ad.Def_InterdepComplexity_BinarySearch

namespace InterdepComplexity

theorem lemma_3_1 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k)
    (Q : ℝ → Bool) (hQ : ∀ γ, Q γ = true ↔ optD ρ σ ≤ γ) :
    (bsearch Q (detCandidates ρ)).1 = optD ρ σ ∧
    (bsearch Q (detCandidates ρ)).2 ≤ Nat.clog 2 (n * k ^ n) ∧
    ∃ x ∈ detTruthful σ, ratioD ρ x = (bsearch Q (detCandidates ρ)).1 := by sorry

end InterdepComplexity
