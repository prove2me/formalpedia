-- Prove2me | Theorems.hex_49.hex_cb.Thm_QseriesFormalization_PartI_Ch04_theta_sum_2_eq_jacobiSeries
-- name    : QseriesFormalization.PartI.Ch04.theta_sum_2_eq_jacobiSeries
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-23T10:34:00.785857+00:00
-- url     : https://prove2.me/theorems/49cb4a41-c9fd-4a90-b634-4dab6dc1fb81
-- title:
--   Pentagonal-type theta series $\sum(-1)^jq^{j(5j+3)/2}$ as a Jacobi series
-- statement:
--   Let $q,Y\in\mathbb{C}$ with $Y\ne0$ and $Y^2=q$. Then the bilateral Jacobi series at the parameters $(Y^5,-Y^3)$ equals
--   $$\sum_{j\in\mathbb{Z}}(-Y^3)^jY^{5j^2}=\sum_{j\in\mathbb{Z}}(-1)^jq^{j(5j+3)/2}.$$
--   This is the second of the two mod-5 theta series used in Chapter 4 for the Rogers-Ramanujan-type product identities.
--
--   These are Lean totalized sums: a nonsummable complex family has tsum $0$. No convergence is asserted without further hypotheses; under $|q|<1$ the bilateral series converge.
-- source:
--   Lean formalization (Xiang Huang) of Hei-Chi Chan, An Invitation to q-Series: From Jacobi's Triple Product Identity to Ramanujan's "Most Beautiful Identity" (World Scientific, 2011), Chapter 4. Lean source: https://github.com/xiangyazi24/invitation-to-qseries-lean/blob/5df34b280b6a9c4a68ab09105b4e5d3c7bbe88d1/QseriesFormalization/Chapter04.lean#L520-L541

import Definitions.hex_bf.hex_b9.Def_QseriesFormalization_DefCoreQSeries
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Chapter 4 — Part I: Some applications of Jacobi's triple product

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 4, pp. 21–30.)

This chapter spins off four named identities from the Jacobi triple
product (Theorem 4.1, Euler's pentagonal theorem, Theorem 4.3, the
quintuple product identity).  The Jacobi triple product is now available;
the remaining infinite applications need the specialization and rewriting
layers connecting those products and bilateral sums to Chan's displayed forms.
-/

open QseriesFormalization
open QseriesFormalization.PartI

open QseriesFormalization.PartI.Ch02 (jacobiInfiniteProduct jacobiInfiniteSeries)
open QseriesFormalization.PartI.Ch03 (finiteJTPRHS)
open Filter

open scoped Topology

variable {R : Type*} [Field R]

/- The infinite Theorem 4.1 equality is now reduced to specializing JTP and
rewriting the resulting product and bilateral series into Chan's displayed form. -/

/-! ## Mod-5 residue factors for Rogers-Ramanujan (Ch7 dependency)

The classical R-R proof needs:
`(q;q)_∞ = ∏_{k=1..5} (q^k;q^5)_∞`.

Each factor `(q^k;q^5)_∞` = `∏'_n (1 - q^(k + 5n))` for `n ≥ 0`. -/

/-! ### Rogers-Ramanujan theta series via JTP at q^5

S₁(q) := ∑'_{j : ℤ} (-1)^j · q^(j(5j+1)/2) — JTP series at Q := Y^5, z := -Y (Y² = q).
S₂(q) := ∑'_{j : ℤ} (-1)^j · q^(j(5j+3)/2) — JTP series at Q := Y^5, z := -Y^3 (Y² = q).
-/

theorem QseriesFormalization.PartI.Ch04.theta_sum_2_eq_jacobiSeries (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) :
    (Ch02.jacobiInfiniteSeries (Y ^ 5) (-Y ^ 3) : ℂ) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 3) / 2) := by sorry
