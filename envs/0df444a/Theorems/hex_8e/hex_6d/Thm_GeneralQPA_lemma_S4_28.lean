-- Prove2me | Theorems.hex_8e.hex_6d.Thm_GeneralQPA_lemma_S4_28
-- name    : GeneralQPA.lemma_S4_28
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:01.682359+00:00
-- url     : https://prove2.me/theorems/8e6dcfd5-af46-5237-ae79-651039a32217
-- title:
--   Lemma S4.28 — explicit $4d^3/(n\epsilon)$ error of the F-symbol approximation, Lipschitz bound for $A_i$
-- statement:
--   Let $\epsilon>0$. For every $[\varsigma]\vdash_d n$ with $[\bar\varsigma]\in R_\epsilon$, every $i$ and every valid environment $[\lambda]$ with $m\ge1$ outputs,
--
--   $$\Big|F\big[[\lambda]\,[m-1]\,[1];[\varsigma-e_i]\,[m];[\varsigma]\big]^2-A_i([\bar\varsigma],R^{[\lambda]})\Big|\le\frac{4d^3}{n\epsilon}.$$
--
--   Moreover, for valid removal rates $R,R'$ of $[\bar\varsigma]\in R_\epsilon$ with the same total $\sum_iR_i=\sum_iR'_i=R>0$,
--
--   $$\big|A_i([\bar\varsigma],R)-A_i([\bar\varsigma],R')\big|\le\frac{R+\epsilon}{R\epsilon}\,\|R-R'\|_1.$$
--
--   Differences from the source:
--   - reading: 'all environment irreps [λ]' → valid environments with m ≥ 1 outputs; reason: the F-symbol carries 1/m
--   - reading: 'valid removal rates R^{[λ]}, R^{[λ′]}' with total R → real vectors with 0 ≤ R_j ≤ ∆̄_{j,j+1}, the same total R > 0; reason: the proof treats real rates (it interpolates between them); R > 0 for (R + ϵ)/(Rϵ)
--   - encoding: F-symbol F[[λ][m−1][1]; [ς−e_i][m]; [ς]] → fSymbol: the square root of Eq. (S19)'s radicand when [ς − e_i] is valid, 0 otherwise; reason: Eq. (S19)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.28, p. 38 (PDF 54)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.28 (Asymptotic behavior of F-symbols), PDF 54. For `[ς] ⊢_d n` with `[ς̄] ∈ R_ϵ`,
every `i` and every environment `[λ]` (`m ≥ 1`), `|F² − A_i([ς̄], R^{[λ]})| ≤ 4d³/(nϵ)` (Eq. (S240));
and for valid removal rates `R, R′` of `[ς̄] ∈ R_ϵ` with the same total `R > 0`,
`|A_i([ς̄], R) − A_i([ς̄], R′)| ≤ ((R + ϵ)/(Rϵ)) ‖R − R′‖₁` (Eq. (S242)). -/
theorem lemma_S4_28 {d : ℕ} (p : Fin d → ℝ) (ϵ : ℝ) (hϵ : 0 < ϵ) :
    (∀ n : ℕ, 1 ≤ n → ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion p ϵ →
      ∀ m : ℕ, 1 ≤ m → ∀ lam : YD d, IsValidEnv ς lam m → ∀ i : Fin d,
        |fSymbol ς lam m i ^ 2 -
            Acoef (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) i| ≤
          4 * (d : ℝ) ^ 3 / (n * ϵ)) ∧
    (∀ x ∈ typicalRegion p ϵ, ∀ Rv Rv' : Fin d → ℝ, IsValidRates x Rv → IsValidRates x Rv' →
      ∀ R : ℝ, 0 < R → ∑ j, Rv j = R → ∑ j, Rv' j = R → ∀ i,
        |Acoef x Rv i - Acoef x Rv' i| ≤ (R + ϵ) / (R * ϵ) * ∑ j, |Rv j - Rv' j|) := by sorry

end GeneralQPA
