-- Prove2me | Theorems.hex_d4.hex_56.Thm_GeneralQPA_theorem_S4_29
-- name    : GeneralQPA.theorem_S4_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:26.835806+00:00
-- url     : https://prove2.me/theorems/d4566f53-ad61-56a5-816c-fff54584ff5b
-- title:
--   Theorem S4.29 — sector-wise one-site utility expansion of overhang removal
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum, $0<\epsilon<\min_{i<j}D_{i,j}$, $R=m/n$ and $[\mu]$ the overhang removal environment with terminal index $i^*$. Then
--
--   $$ {}^kf^{[\varsigma][m]}_{[\mu],\mathrm{one}}=1-\frac1n\Big(\sum_{i\ne k}\frac{p_i}{\bar\Delta_{k,i}D_{k,i}}+\sum_{i=k+1}^{i^*}\Big(\frac1{\bar\Delta_{k,i}}-\frac1R\Big)\Big)+o_{d,r,\epsilon}(n^{-1}),$$
--
--   uniformly in $R$ (i.e. in $m\ge1$) and in $[\bar\varsigma]\in R_\epsilon$.
--
--   Differences from the source:
--   - encoding: the integer terminal index i* = min{i | ∆_{k,i+1} > m} → realTerminal of [ς̄] at R = m/n (∆̄_{k,i+1} > R ⇔ ∆_{k,i+1} > m); reason: the same index
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: O^{(n)} / o-terms with subscripts → explicit ∃ K, N (resp. ∀ η ∃ N) quantifiers placed before the uniformly quantified variables; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.29, p. 39 (PDF 55)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.29, PDF 55. For a nondegenerate sorted spectrum and `0 < ϵ < min D`, with
`R = m/n` and `[µ]` the overhang removal rule with terminal index `i*`:
`kf^{[ς] [m]}_{[µ], one} = 1 − (1/n)(Σ_{i≠k} p_i/(∆̄_{k,i} D_{k,i}) + Σ_{i=k+1}^{i*} (1/∆̄_{k,i} − 1/R)) + o_{d,r,ϵ}(n^{−1})`
(Eq. (S257)), uniformly in `R` (i.e. in `m`) and `[ς̄] ∈ R_ϵ`. -/
theorem theorem_S4_29 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion p ϵ →
        |sectorUtilityOne ς (overhangRemoval ς k m) m k p -
            (1 - (1 / (n : ℝ)) * oneSiteCoeff p k ((m : ℝ) / n) (normalized ς n))| ≤ η / n := by sorry

end GeneralQPA
