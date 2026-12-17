-- Prove2me | Theorems.hex_83.hex_d2.Thm_SwitchbackFLD_two_price_cumulative_sandwich
-- name    : SwitchbackFLD.two_price_cumulative_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:41.944581+00:00
-- url     : https://prove2.me/theorems/83d2707a-64a0-59df-923d-b726967dd1a9
-- title:
--   Pathwise bounds for sales under two separated purchase thresholds
-- statement:
--   Fix a two-price path through period $T$ and two thresholds $l,h$ with $l+r\le h-r$, $r>0$. At each price, a buyer accepts whenever her value exceeds or equals that price’s threshold plus $r$, and acceptance implies value at least the threshold minus $r$. Let $H$ be the high-price periods and $L$ the arrival periods followed by a low price at or before $T$, including the arrival period itself. Then
--   $$
--   \sum_{t\in H}D_t(h+r)\le \sum_{t\in H}C_t\le\sum_{t\in H}D_t(h-r),
--   $$
--   and
--   $$
--   \sum_{t\in L}D_t(l+r)\le\sum_{t=1}^T C_t\le\sum_{t=1}^T D_t(l-r).
--   $$
--
--   These inequalities express total-sales bounds in terms of arrival cohorts while allowing decisions near the thresholds to depend on the history.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.2 pp. 36–37, pathwise benchmark comparison (34) and final-low-price accounting. Direct sandwich variant of that argument.

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD MeasureTheory

theorem SwitchbackFLD.two_price_cumulative_sandwich (S q : Fin 2 → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (hm : SalesMeasurable S q d P) (T : ℕ) (ι : ℕ → Fin 2)
    (lo hi r : ℝ) (hr : 0 < r) (hgap : lo + r ≤ hi - r)
    (policy : ∀ t, 1 ≤ t → ∀ ω, let z := if ι (t-1) = 0 then hi else lo
      (z+r ≤ P.val ω → BuysAt S q d P ι ω t) ∧
      (BuysAt S q d P ι ω t → z-r ≤ P.val ω)) :
    let I := Finset.Icc 1 T
    let H := I.filter (fun t => ι (t-1) = 0)
    let L := I.filter (fun t => ∃ u ∈ Finset.Icc t T, ι (u-1) ≠ 0)
    (∑ t ∈ H, staticDemand P t (hi+r)) ≤ (∑ t ∈ H, totalSales S q d P ι t) ∧
    (∑ t ∈ H, totalSales S q d P ι t) ≤ (∑ t ∈ H, staticDemand P t (hi-r)) ∧
    (∑ t ∈ L, staticDemand P t (lo+r)) ≤ (∑ t ∈ I, totalSales S q d P ι t) ∧
    (∑ t ∈ I, totalSales S q d P ι t) ≤ (∑ t ∈ I, staticDemand P t (lo-r)) := by sorry
