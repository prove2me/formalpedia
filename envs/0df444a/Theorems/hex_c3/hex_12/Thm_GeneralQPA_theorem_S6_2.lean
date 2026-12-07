-- Prove2me | Theorems.hex_c3.hex_12.Thm_GeneralQPA_theorem_S6_2
-- name    : GeneralQPA.theorem_S6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:40.133875+00:00
-- url     : https://prove2.me/theorems/c3122d18-0929-53a2-a9f0-4ee9ca3a77b9
-- title:
--   Theorem S6.2 — sector-wise asymptotic optimality of overhang removal
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum, $0<\epsilon<\min_{i<j}D_{i,j}$, and $[\mu]$ the overhang removal environment. For fixed $m\ge1$ and the all-site loss, for all sufficiently large $n$ and uniformly in $[\bar\varsigma]\in R_\epsilon$,
--
--   $$\max_{[\lambda]\ \mathrm{valid}}{}^kf^{[\varsigma][m]}_{[\lambda],\mathrm{all}}={}^kf^{[\varsigma][m]}_{[\mu],\mathrm{all}}.$$
--
--   For the one-site loss, ${}^kf^{[\varsigma][m]}_{[\lambda],\mathrm{one}}\le{}^kf^{[\varsigma][m]}_{[\mu],\mathrm{one}}+o_{d,p,\epsilon}(n^{-1})$ uniformly in $[\bar\varsigma]\in R_\epsilon$, all valid environments $[\lambda]$ and all $m$.
--
--   Differences from the source:
--   - reading: max over valid [λ] equals kf at [µ] → [µ] is valid and kf_all(λ) ≤ kf_all(µ) for every valid [λ]; reason: the same statement
--   - reading: 'equivalently, sup_m sup_ς sup_λ […] = o(n^{−1})' → ∀ η > 0 ∃ N ∀ n ≥ N ∀ m ≥ 1 ∀ [ς̄] ∈ R_ϵ ∀ valid [λ]: kf_one(λ) ≤ kf_one(µ) + η/n; reason: Eqs. (S523)–(S524)
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S6.2, p. 69 (PDF 85)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S6.2 (Sector-wise asymptotic optimality), PDF 85. Nondegenerate sorted spectrum,
`0 < ϵ < min D`, `[µ]` the overhang removal rule. For fixed `m` and the all-site loss, for all
sufficiently large `n`, uniformly in `[ς̄] ∈ R_ϵ`, `max_{[λ] valid} kf_all(λ) = kf_all(µ)`
(Eq. (S522)). For the one-site loss, `kf_one(λ) ≤ kf_one(µ) + o_{d,p,ϵ}(n^{−1})` uniformly in
`[ς̄] ∈ R_ϵ`, all valid `[λ]` and `m` (Eqs. (S523)–(S524)). -/
theorem theorem_S6_2 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion p ϵ →
        IsValidEnv ς (overhangRemoval ς k m) m ∧
        ∀ lam : YD d, IsValidEnv ς lam m →
          sectorUtilityAll ς lam m k p ≤ sectorUtilityAll ς (overhangRemoval ς k m) m k p) ∧
    (∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion p ϵ → ∀ lam : YD d, IsValidEnv ς lam m →
        sectorUtilityOne ς lam m k p ≤
          sectorUtilityOne ς (overhangRemoval ς k m) m k p + η / n) := by sorry

end GeneralQPA
