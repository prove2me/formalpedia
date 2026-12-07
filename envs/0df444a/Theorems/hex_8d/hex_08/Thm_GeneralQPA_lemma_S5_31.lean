-- Prove2me | Theorems.hex_8d.hex_08.Thm_GeneralQPA_lemma_S5_31
-- name    : GeneralQPA.lemma_S5_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:22.967716+00:00
-- url     : https://prove2.me/theorems/8d08f519-853f-5a4d-bb88-c1ffba214676
-- title:
--   Lemma S5.31 — moment bounds for occupancies on the (dual) totally symmetric irreps
-- statement:
--   Let $p\in\mathbb R^d_{\ge0}$, $m\in\mathbb N$, $A>0$ and $\mu_1\in\mathbb N$, and let $\#_k$ count the entries $k$ of a Weyl tableau.
--
--   1. For $[\nu]=[\mu_1,\dots,\mu_1,0]$ and $p_i>p_k$ for $i\ne k$:
--   $$\langle(\#_k+A)^m\rangle_{W(p,[\nu])}\le m!\Big(A+m-1+\sum_{i\ne k}\frac{p_k}{D_{i,k}}\Big)^m.$$
--   2. For $[\mu]=[\mu_1,0,\dots,0]$ and $p_k>p_i$ for $i\ne k$:
--   $$\langle(\mu_1-\#_k+A)^m\rangle_{W(p,[\mu])}\le m!\Big(A+m-1+\sum_{i\ne k}\frac{p_i}{D_{k,i}}\Big)^m.$$
--
--   Powers are ordinary powers, as printed. The bounds control the target-row occupancy in the nonasymptotic sector-wise bounds.
--
--   Differences from the source:
--   - reading: m ∈ ℕ → every m ∈ ℕ including 0 (both sides equal 1 there); reason: no instance changes for m ≥ 1
--   - reading: p (a spectrum) → p ∈ ℝ^d_{≥0}; reason: Weyl distributions with nonnegative weights
--   - encoding: Weyl tableaux and #_k → GT patterns; reason: the standard bijection
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.31, p. 58 (PDF 74)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.31 (Averages of occupation numbers on the (dual) totally symmetric subspace), PDF 74.
Let `m ∈ ℕ`, `A > 0`. For `[ν] = [µ_1, …, µ_1, 0]` and `p_i > p_k ≥ 0` (`i ≠ k`):
`⟨(#_k + A)^m⟩_{W(p,[ν])} ≤ m! (A + m − 1 + Σ_{i≠k} p_k/D_{i,k})^m` (Eq. (S426)). For
`[µ] = [µ_1, 0, …, 0]` and `p_k > p_i ≥ 0` (`i ≠ k`):
`⟨(µ_1 − #_k + A)^m⟩_{W(p,[µ])} ≤ m! (A + m − 1 + Σ_{i≠k} p_i/D_{k,i})^m` (Eq. (S427)). Ordinary
powers, as printed. -/
theorem lemma_S5_31 {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (k : Fin d) (m : ℕ) (A : ℝ)
    (hA : 0 < A) (μ1 : ℕ) :
    ((∀ i, i ≠ k → p k < p i) →
      weylAvg (fun i : Fin d => if i.val + 1 < d then (μ1 : ℤ) else 0) p
          (fun w => ((weightCount w k : ℝ) + A) ^ m) ≤
        (Nat.factorial m : ℝ) *
          (A + m - 1 + ∑ i ∈ Finset.univ.erase k, p k / specGap p i k) ^ m) ∧
    ((∀ i, i ≠ k → p i < p k) →
      weylAvg (fun i : Fin d => if i.val = 0 then (μ1 : ℤ) else 0) p
          (fun w => ((μ1 : ℝ) - weightCount w k + A) ^ m) ≤
        (Nat.factorial m : ℝ) *
          (A + m - 1 + ∑ i ∈ Finset.univ.erase k, p i / specGap p k i) ^ m) := by sorry

end GeneralQPA
