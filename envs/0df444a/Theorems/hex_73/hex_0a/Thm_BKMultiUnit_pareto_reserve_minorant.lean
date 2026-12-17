-- Prove2me | Theorems.hex_73.hex_0a.Thm_BKMultiUnit_pareto_reserve_minorant
-- name    : BKMultiUnit.pareto_reserve_minorant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:52:46.588476+00:00
-- url     : https://prove2.me/theorems/730a56f9-c947-58fa-ac2b-7096722b9ad6
-- title:
--   A Pareto lower bound on the survival function below a monopoly price
-- statement:
--   Let $r>0$ be a monopoly price for a $\lambda$-regular law and let $p=\Pr[V\ge r]>0$, where $0<\lambda\le1$. Then
--   $$
--   (1-\lambda)p^{-\lambda}\le1,\qquad
--   \Pr[V\ge tr]\ge(1+(p^{-\lambda}-1)t)^{-1/\lambda}\quad(0\le t\le1).
--   $$
--   The first inequality is the monopoly-quantile lower bound. The second compares the survival curve up to the reserve with that of the truncated generalized Pareto law with matching monopoly price and quantile.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Proof of Proposition 4.1, pp. 20–22, citing the monopoly quantile bound of Schweizer and Szech (2019), Proposition 4, and the Pareto comparison in cases (i) and (ii).

import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.pareto_reserve_minorant (lam : ℝ) (hl : lam ∈ Set.Ioc (0:ℝ) 1) (μ : Measure ℝ) (hμ : μ ∈ lambdaRegClass lam)
    (r : ℝ) (hr : IsMonopolyReserve μ r) (hr0 : 0 < r) (hp : 0 < SinglePointPricing.Det.sf μ r) :
    (1-lam)*(1/SinglePointPricing.Det.sf μ r)^lam ≤ 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    (1+((1/SinglePointPricing.Det.sf μ r)^lam-1)*t)^(-1/lam) ≤ SinglePointPricing.Det.sf μ (t*r) := by sorry
