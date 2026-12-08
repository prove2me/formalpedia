-- Prove2me | Theorems.hex_7d.hex_ea.Thm_IndistCorr_lemma_4_3_bosons
-- name    : IndistCorr.lemma_4_3_bosons
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:57.745944+00:00
-- url     : https://prove2.me/theorems/7dea2f14-d751-57d7-919a-dfcadccb402c
-- title:
--   Lemma 4.3 (bosons) (corrected: $N\ge3$, single-particle space $H_K$): an $N$-boson state has Slater rank one iff every $R_{|a\rangle}|v\rangle$ has Slater rank one or is zero
-- statement:
--   A pure $N$-boson state $|v\rangle$, $N\ge3$, with single-particle space $H_K$ has Slater rank one (Definition 4.1) if and only if for every $|a\rangle\in H_K$ the $(N-1)$-boson state
--   $$R_{|a\rangle}|v\rangle=N\sum_{i_1,\dots,i_N=1}^Kv_{i_1\dots i_N}a_{i_N}b^\dagger_{i_1}\cdots b^\dagger_{i_{N-1}}|0\rangle\qquad(71)$$
--   has Slater rank one or is zero.
--
--   Differences from the source:
--   - correction: "A pure N-boson state" (any N) → N = n + 1 with n ≥ 2, i.e. N ≥ 3; reason: at N = 2 every R_|a⟩|v⟩ is a one-boson state, always of Slater rank one or zero, so the printed equivalence would make every two-boson state Slater rank one — false for v = diag(1, 1)/2 (Slater rank 2); Section 4.4 treats "three- and multi-boson states"
--   - correction: "∀|a⟩ ∈ H_{2K}", Σ_{i₁…i_N = 1}^{2K} → |a⟩ ∈ H_K, sums over 1..K; reason: typo: in Section 4.4 the bosonic single-particle space is K-dimensional ((70) sums to K)
--   - reading: "pure N-boson state" (no normalization printed) → symmetric v with N! Σ|v|² = 1; reason: the norm induced by b†_{i₁}⋯b†_{i_N}|0⟩, the bosonic counterpart of (60); both sides of the criteria are scale invariant
--   - encoding: Definition 4.1: in some basis |v⟩ = (1/√N) b†₁⋯b†₁|0⟩ → IsBosSlaterRankOne: transformTensor U v = c • bosProductTensor for a unitary U and c ≠ 0; reason: the definition fixes the form of the state; the printed prefactor 1/√N normalizes only for N = 2 (the norm of b†₁ᴺ|0⟩ is √N!), and the criteria apply it to unnormalized R_|a⟩|v⟩
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.3 (bosons), p. 25 (PDF 25)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.3 (bosons)** (arXiv:quant-ph/0203060v1, p. 25; `N ≥ 3`, single-particle space `H_K`). A
pure `N`-boson state `|v⟩` (`N = n + 1`) has Slater rank one (Definition 4.1) if and only if for
every `|a⟩ ∈ H_K` the `(N−1)`-boson state `R_|a⟩|v⟩ = N Σ v_{i₁…i_N} a_{i_N} b†_{i₁}⋯b†_{i_{N−1}}|0⟩`
(71) has Slater rank one or is zero. -/
theorem lemma_4_3_bosons (K n : ℕ) (hn : 2 ≤ n) (v : (Fin (n + 1) → Fin K) → ℂ)
    (hv : IsBosStateN v) :
    IsBosSlaterRankOne v ↔
      ∀ a : Fin K → ℂ, IsBosSlaterRankOne (contractLast a v) ∨ contractLast a v = 0 := by sorry

end IndistCorr
