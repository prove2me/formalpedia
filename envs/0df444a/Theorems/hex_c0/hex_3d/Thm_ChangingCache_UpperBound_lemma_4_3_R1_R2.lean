-- Prove2me | Theorems.hex_c0.hex_3d.Thm_ChangingCache_UpperBound_lemma_4_3_R1_R2
-- name    : ChangingCache.UpperBound.lemma_4_3_R1_R2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T07:15:05.870865+00:00
-- url     : https://prove2.me/theorems/c03d659a-a4f0-4cf5-9da4-1e942dbd77fc
-- title:
--   Lemma 4.3, (R1)–(R2) part: reduction to LRU-always-misses and cold-only OPT
-- statement:
--   **Normal form (R1)–(R2), quantitative form of the request-sequence reduction.**
--
--   Let the page set be infinite. Fix a capacity sequence $m:\mathbb N\to\mathbb N$ for the policies (a memory profile; no property of it is needed), an arbitrary capacity law $C:\mathbb N\to\mathbb N$ for LRU, a finite request sequence $\sigma$, and a legal policy $S$ for $\sigma$ on $m$ with $F_S$ misses. Then there exist a request sequence $\sigma'$ and a legal policy $S'$ for $\sigma'$ on the same profile $m$ such that:
--
--   1. every request of $\sigma'$ misses in LRU with capacity law $C$ (Property (R1));
--   2. every miss of $S'$ is cold (Property (R2));
--   3. $S'$ has exactly as many misses on $\sigma'$ as $S$ has on $\sigma$;
--   4. LRU misses on $\sigma$ at most as often as the length of $\sigma'$:
--   $$F_{\mathrm{LRU}}(\sigma)\ \le\ |\sigma'| = F_{\mathrm{LRU}}(\sigma').$$
--
--   Applied with $S$ an OPT for $\sigma$, this is the (R1)/(R2) part of Lemma 4.3: if LRU misses more than $s$ times as often as OPT on $\sigma$, then the same holds on $\sigma'$, because $S'$ has only cold misses and is therefore optimal (Observation 3.1). It holds for every capacity law, in particular for $C(k)=a\,m(\lfloor k/s\rfloor)$ under any $(a,s)$ augmentation.
--
--   **Formalization Note.** The conclusion keeps the policy $S'$ explicit, which is what the later steps (eager discarding, Lemma 4.7) need; the greedy clause of Lemma 4.3 is not included.
-- source:
--   M. A. Bender, D. DeLayo, P. Kundu, C. McGuffey, Z. Stefankovic, Z. Wang, Caching with a Changing Cache Size, STOC 2027 submission #93, Section 4, p. 8, Lemma 4.3 (Request-sequence reduction), Properties (R1), (R2) of Definition 4.1 (p. 7), with Lemmas 4.4-4.5 (stack-depth domination, coupling held pages by rank)

import Mathlib
import Definitions.hex_d1.hex_4f.Def_ChangingCache_UpperBound_NormalForm

namespace ChangingCache.UpperBound
theorem lemma_4_3_R1_R2 {α : Type*} [DecidableEq α] [Infinite α] (C m : ℕ → ℕ) (σ : List α)
    (S : ℕ → Finset α) (hS : IsLegal m σ S) :
    ∃ (σ' : List α) (S' : ℕ → Finset α),
      IsLegal m σ' S' ∧ AllMissesCold σ' S' ∧ LRUAlwaysMisses C σ' ∧
      policyMisses σ' S' σ'.length = policyMisses σ S σ.length ∧
      (lruRun C σ).misses ≤ σ'.length := by sorry
end ChangingCache.UpperBound
