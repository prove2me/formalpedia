-- Prove2me | Theorems.hex_95.hex_90.Thm_GeneralQPA_lemma_S5_36
-- name    : GeneralQPA.lemma_S5_36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:29.097677+00:00
-- url     : https://prove2.me/theorems/9590acc4-91cb-59bd-8064-434bdc451e43
-- title:
--   Lemma S5.36 — sector-wise bounds $1-\sum_j c_j/(n\bar\Delta_{j,j+1})$ lift to overall bounds
-- statement:
--   Let $p$ be a sorted spectrum with $p_k$ nondegenerate, $d\ge2$, $m\ge1$, $J=\{1\}$ ($k=1$), $\{d-1\}$ ($k=d$), $\{k-1,k\}$ otherwise, $D_{k,\min}=\min_{j\in J}D_{j,j+1}$, $c=12$, $N_0=8c^2D_{k,\min}^{-2}\ln(4c^2D_{k,\min}^{-2})$ and $N=\max(N_0,2m/D_{k,k+1})$ for $k<d$, $N=N_0$ for $k=d$. Let $c_j\ge0$. If a (nonnegative) sector-wise utility satisfies
--
--   $$f^{[\varsigma]}\ge1-\sum_{j\in J}\frac{c_j}n\frac1{\bar\Delta_{j,j+1}}$$
--
--   on every sector with $n\ge m/\bar\Delta_{k,k+1}$ (no condition for $k=d$), then for every $n\ge N$ the overall utility $\mathcal F=\langle f^{[\varsigma]}\rangle_{\mathrm{SW}(p,n)}$ satisfies
--
--   $$\mathcal F\ge1-\sum_{j\in J}\frac{c_j}{nD_{j,j+1}}-R,\qquad R\le\frac{4\sqrt{\ln n}}{n^{3/2}}\Big(1+6\frac{\sum_{j\in J}c_j}{D_{k,\min}^2}\Big).$$
--
--   Differences from the source:
--   - reading: 'the sector-wise utility f^{[ς]}(T)' and 'the overall utility F(T)' → any nonnegative f on diagrams and its SW(p,n) average; reason: Eq. (24); utilities are nonnegative
--   - reading: the sector bound with 1/∆̄_{j,j+1} → required only on sectors with all ∆_{j,j+1} > 0, j ∈ J (elsewhere its right side is −∞); reason: n ≥ m/∆̄_{k,k+1} is ∆_{k,k+1} ≥ m
--   - encoding: d ≥ 2 implicit (J nonempty) → hypothesis 2 ≤ d; reason: D_{k,min} and N_0 are undefined for d = 1
--   - encoding: 'F ≥ 1 − Σ − R where R ≤ …' → ∃ R with both inequalities; reason: the same statement
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.36, p. 65 (PDF 81)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.36 (Overall lower bound), PDF 81. Let `J` be as in Eq. (S489),
`D_{k,min} = min_{j∈J} D_{j,j+1}`, `c = 12`, and `N` as in Eq. (S492). If the sector-wise utility
satisfies `f^{[ς]} ≥ 1 − Σ_{j∈J} (c_j/n)(1/∆̄_{j,j+1})` (with `c_j ≥ 0`) whenever `n ≥ m/∆̄_{k,k+1}`
(`k < d`; no condition for `k = d`), then for `n ≥ N` the overall utility satisfies
`F ≥ 1 − Σ_{j∈J} c_j/(n D_{j,j+1}) − R` with `R ≤ (4√(ln n)/n^{3/2})(1 + 6 Σ_{j∈J} c_j/D_{k,min}²)`
(Eqs. (S490)–(S491)). Here the overall utility is the SW average of the (nonnegative) sector-wise
utility, and the hypothesis is required only on sectors where all gaps `∆_{j,j+1}`, `j ∈ J`, are
positive (elsewhere its right-hand side is `−∞`). -/
theorem lemma_S5_36 {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (hk : IsNondegAt p k) (m : ℕ) (hm : 1 ≤ m) (c : Fin d → ℝ) (hc : ∀ j, 0 ≤ c j) (n : ℕ)
    (hn : thresholdN p k m ≤ n) (f : YD d → ℝ) (hf0 : ∀ ς, 0 ≤ f ς)
    (hf : ∀ ς ∈ partitionsOf d n,
      (∀ j ∈ Jset d k, ∀ h : j.val + 1 < d, 0 < ς j - ς (nextRow j h)) →
      (∀ h : k.val + 1 < d, (m : ℤ) ≤ ς k - ς (nextRow k h)) →
      1 - ∑ j ∈ Jset d k, c j /
          (if h : j.val + 1 < d then ((ς j - ς (nextRow j h) : ℤ) : ℝ) else 1) ≤ f ς) :
    ∃ R : ℝ, 1 - ∑ j ∈ Jset d k, c j / (n * adjSpecGap p j) - R ≤ swAvg p n f ∧
      R ≤ 4 * Real.sqrt (Real.log n) / (n : ℝ) ^ ((3 : ℝ) / 2) *
        (1 + 6 * (∑ j ∈ Jset d k, c j) / DkMin p k ^ 2) := by sorry

end GeneralQPA
