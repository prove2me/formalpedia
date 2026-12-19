-- Prove2me | Theorems.hex_5a.hex_47.Thm_BoundedRandDistortion_lemma_7_4_pruning_survivor
-- name    : BoundedRandDistortion.lemma_7_4_pruning_survivor
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:27.465416+00:00
-- url     : https://prove2.me/theorems/5a473133-6acd-5125-8985-53d1a7b47064
-- title:
--   Lemma 7.4 — a near-optimal candidate survives $\beta$-Quasi-Kernel Pruning
-- statement:
--   Let $\alpha\ge0$ and $\beta\in(\frac12,1]$. For every strongly $(\alpha,\beta)$-consistent biased metric and every quasi-kernel $S$ of the $\beta$-majority digraph, some $j\in S$ has $\mathrm{SC}(j)\le(1+4\alpha)\,\mathrm{SC}(i^*)$.
--
--   Differences from the source:
--   - reading: α unrestricted → 0 ≤ α; reason: Section 7 uses α as a nonnegative parameter; α ≥ 0 is needed in the case i* ∈ S
--   - encoding: the remaining candidates after β-Quasi-Kernel Pruning → every quasi-kernel S of the β-majority digraph; reason: pruning may return any quasi-kernel
-- source:
--   arXiv:2602.08871v2, Lemma 7.4, p. 34 (PDF 36)

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 7.4 (PDF p. 36). For `α ≥ 0`, `β ∈ (1/2, 1]` and a strongly `(α, β)`-consistent biased
metric, every quasi-kernel `S` kept by `β`-Quasi-Kernel Pruning contains a candidate `j` with
`SC(j) ≤ (1 + 4α) SC(i*)`. -/
theorem lemma_7_4_pruning_survivor {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 1 / 2 < β)
    (hβ1 : β ≤ 1) (hB : IsStronglyConsistent E B α β) (S : Finset C)
    (hS : IsQuasiKernel (majorityDigraph E β) S) :
    ∃ j ∈ S, scB E B j ≤ (1 + 4 * α) * scB E B B.istar := by sorry

end BoundedRandDistortion
