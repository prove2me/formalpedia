-- Prove2me | Theorems.hex_d1.hex_8e.Thm_DownstreamSwap_lemma_6
-- name    : DownstreamSwap.lemma_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:50.680595+00:00
-- url     : https://prove2.me/theorems/d18e95eb-4eb2-5311-bcd5-84ae4448a9be
-- title:
--   Lemma 6 — at most $(nk^2)^{k(d+1)}$ realizable best-response partitions of an $n$-point set (corrected: $n\ge1$ for the second inequality)
-- statement:
--   Let $C\subseteq[0,1]^d$ be convex and compact, $k\ge1$, and $\mathcal C_\epsilon\subseteq C$ finite with $n=|\mathcal C_\epsilon|$. Then
--   $$|\mathcal D_k(\mathcal C_\epsilon)|\le\sum_{i=0}^{k(d+1)}\binom{\binom k2 n}{i},$$
--   and, if $n\ge1$, $\sum_{i=0}^{k(d+1)}\binom{\binom k2 n}{i}\le(nk^2)^{k(d+1)}$.
--
--   Differences from the source:
--   - generalization: C_ε an ℓ∞-net of C (Definition 5) → any finite subset C_ε of C; reason: the count uses only that C_ε is a finite subset of C; every ℓ∞-net is one, so the Lean statement specializes to the paper's
--   - correction: |D_k(C_ε)| ≤ Σ ≤ (nk²)^{k(d+1)} for every n → the second inequality under n ≥ 1; reason: for C_ε = ∅ (n = 0) the middle sum is binom(0,0) = 1 while (0·k²)^{k(d+1)} = 0; see DISPROOF.md. The first inequality is stated for all n
--   - encoding: k ∈ ℕ actions → k ≥ 1 (NeZero k), actions Fin k with smallest-index tie-break; reason: an agent has at least one action
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 6, p. 14

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions

namespace DownstreamSwap

/-- **Lemma 6** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 6, p. 14). Fix `C_ε ⊂ C ⊂ [0,1]^d` with `n = |C_ε|`. Then
`|D_k(C_ε)| ≤ ∑_{i=0}^{k(d+1)} binom(binom(k,2)·n, i) ≤ (n k²)^{k(d+1)}`.

**Formalization Note.**
* `C` is a convex compact subset of `[0,1]^d` (Section 1.1); `C_ε` is any finite subset of `C`
  (every `ℓ∞`-net of Definition 5 is one; the count does not use the net property).
* `D_k(C_ε)` is `realizablePartitions C Cε k` (tie-broken best responses included); `k ≥ 1`.
* Both inequalities are stated, in `ℕ`. The second needs `n ≥ 1`: for `C_ε = ∅` the middle sum is
  `binom(0, 0) = 1` while `(0·k²)^{k(d+1)} = 0` (see `DISPROOF.md`); the first holds for all `n`.
-/
theorem lemma_6 (d k : ℕ) [NeZero k] (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C)
    (hcomp : IsCompact C) (hcube : C ⊆ cube d) (Cε : Finset (Fin d → ℝ))
    (hsub : (↑Cε : Set (Fin d → ℝ)) ⊆ C) :
    (realizablePartitions C Cε k).card ≤
        ∑ i ∈ Finset.range (k * (d + 1) + 1), Nat.choose (Nat.choose k 2 * Cε.card) i ∧
      (1 ≤ Cε.card →
        ∑ i ∈ Finset.range (k * (d + 1) + 1), Nat.choose (Nat.choose k 2 * Cε.card) i ≤
          (Cε.card * k ^ 2) ^ (k * (d + 1))) := by sorry

end DownstreamSwap
