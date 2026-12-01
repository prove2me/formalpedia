-- Prove2me | Theorems.hex_64.hex_98.Thm_ThomasseCharbit_weighted_neighborhood_packing
-- name    : ThomasseCharbit.weighted_neighborhood_packing
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-01T06:07:24.613966+00:00
-- url     : https://prove2.me/theorems/649858f8-7d10-5fc2-aecc-ce650a849177
-- title:
--   Weighted neighborhood packing and its equality conditions
-- statement:
--   Give a finite set $V$ nonnegative weights summing to one. Let $S$ be a nonempty set of $s$ sources and let $v$ have weight at least that of each source. Each source $w$ has a set of targets $T_w$. Assume these target sets are pairwise disjoint and all omit $v$. Some $w\in S$ then satisfies $p(w)+s\,p(T_w)\le1$, where the weight of a set is the sum of its members’ weights. If every source has score at least one, every source has weight $p(v)$ and each positive-weight vertex other than $v$ belongs to a target set. Taking $T_w$ to be an open neighborhood gives the corresponding graph statement.
-- source:
--   Thomassé–Charbit research notes, regular-elections/weighted-independence-bound.md, “The packing that includes the self-weight,” and regular-elections/small-independence-rooted-packing-audit.md, “Positive equality at the boundary.” The finitary weighting argument here extracts the stated sum and its equality conditions. The distance-layer construction applied separately in the notes adapts Patrick Hompe, arXiv:1908.02902, https://arxiv.org/abs/1908.02902, Lemma 2.2 and Theorems 2.1–2.3.

import Mathlib

theorem ThomasseCharbit.weighted_neighborhood_packing {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (nonneg : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1)
    (v : V) (sources : Finset V) (ne : sources.Nonempty) (targets : V → Finset V)
    (heaviest : ∀ w ∈ sources, p w ≤ p v)
    (pairwise : ∀ i ∈ sources, ∀ j ∈ sources, i ≠ j → Disjoint (targets i) (targets j))
    (avoid : ∀ i ∈ sources, v ∉ targets i) :
    (∃ w ∈ sources, p w + (sources.card : ℝ) * (∑ x ∈ targets w, p x) ≤ 1) ∧
    ((∀ w ∈ sources, 1 ≤ p w + (sources.card : ℝ) * (∑ x ∈ targets w, p x)) →
      (∀ w ∈ sources, p w = p v) ∧
      (∀ x, x ≠ v → 0 < p x → ∃ w ∈ sources, x ∈ targets w)) := by sorry
