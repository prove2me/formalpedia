-- Prove2me | Theorems.hex_cb.hex_d8.Thm_BKMultiUnit_truncExp_beta_revenue
-- name    : BKMultiUnit.truncExp_beta_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:14:27.301154+00:00
-- url     : https://prove2.me/theorems/cbd813f8-9645-5438-8835-ac8198d47c86
-- title:
--   Truncated exponential VCG revenue as two beta tail integrals
-- statement:
--   Let $p$ be the beta density with parameters $n+1$ and $t$, where $n,t\ge1$. For a truncation quantile $q\in(0,1)$ define the upper-tail integrals $P(q)=\int_q^1p(x)\,dx$ and $H(q)=\int_q^1(-\log x)p(x)\,dx$. Then
--   $$
--   \mathrm{RevVCG}_{n:n+t}(F_{(0,1/q)})=\frac{n}{q}\left(1-P(q)-\frac{H(q)}{\log q}\right).
--   $$
--   This separates the VCG revenue into the contribution of the top atom and the contribution of values below the reserve.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Appendix E.1, proof of Lemma E.1, pp. 37–38, revenue display preceding equation (2). The factor a times B(n+1,t) equals n.

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_9c.hex_14.Def_BKMultiUnit_betaDensity

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.truncExp_beta_revenue (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (revVCG n (n+t) (truncExp (1/q))).toReal =
      (n:ℝ)/q * (1 - (∫ x in q..1, betaDensity n t x) -
        (∫ x in q..1, -Real.log x * betaDensity n t x) / Real.log q) := by sorry
