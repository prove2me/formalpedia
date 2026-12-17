-- Prove2me | Theorems.hex_ca.hex_81.Thm_MmsApsXos_theorem_C_4
-- name    : MmsApsXos.theorem_C_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:56.255245+00:00
-- url     : https://prove2.me/theorems/ca81bccd-0c95-5da4-b5bb-02d3d8bd0fb3
-- title:
--   α-APS allocations w.p. 1 − 1/n for small items, α ∈ [1/4, 3/11)
-- statement:
--   For every $\alpha\in[1/4,3/11)$ there is $n_\alpha$ such that for all $n\ge n_\alpha$: for every instance of $m$ goods and $n$ agents with XOS valuations and APS-partitions (entitlement $1/n$) satisfying Lemma A.2 and Claim A.1, there is a probability distribution over allocations of all goods under which, with probability at least $1-1/n$, every agent receives $v_i(P_i)\ge\alpha\cdot\mathrm{APS}(M,v_i,1/n)$.
--
--   Differences from the source:
--   - reading: there exists an allocation algorithm that with probability 1 − 1/n produces an allocation → there is a distribution over allocations giving the success event probability ≥ 1 − 1/n; reason: an allocation algorithm's output is a distribution over allocations; 'with probability 1 − 1/n' is a lower bound
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: item set M, allocation (P_1,…,P_n) of M → items Fin m with M = univ, allocation a labelling P : Fin m → Fin n; reason: Lean convention; every finite item set and every partition of it into n labelled parts is covered
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.4, p. 49

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm

namespace MmsApsXos

/-- **Theorem C.4** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.4,
p. 49). For every `α ∈ [1/4, 3/11)` there is `n_α` such that for all `n ≥ n_α`: for every
instance of `m` goods and `n` agents with XOS valuations and APS-partitions satisfying Lemma A.2
and Claim A.1, there is an allocation algorithm that with probability `1 − 1/n` produces an
allocation where each agent receives at least an `α`-fraction of her APS.

**Formalization Note.** "An allocation algorithm that with probability `1 − 1/n` produces" is
read as a probability distribution `μ` over allocations (labellings `Fin m → Fin n` of all
items) under which every agent gets `v_i(P_i) ≥ α·APS(M, v_i, 1/n)` with probability at least
`1 − 1/n`. The APS-partitions have entitlement `1/n`, are in the normal form of Lemma A.2, and
all items are small (`v_i(e) < α`). -/
theorem theorem_C_4 (α : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i, IsNormalAPSPartition Finset.univ (v i) (1 / (n : ℝ)) (lam i)) →
        (∀ i, SmallItems Finset.univ (v i) α) →
        ∃ μ : PMF (Fin m → Fin n), ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
          μ.toOuterMeasure
            {P | ∀ i, α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) (v i) Finset.univ ≤
              v i (AnyPriceShare.Bidding.allocBundle P i)} := by sorry

end MmsApsXos
