-- Prove2me | Theorems.hex_98.hex_c2.Thm_BKMultiUnit_lemma_4_4
-- name    : BKMultiUnit.lemma_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:41.118863+00:00
-- url     : https://prove2.me/theorems/98c2d4d3-32d6-5ef0-af94-3fb2b74aac97
-- title:
--   Lemma 4.4 — VCG and Bayesian-optimal revenues as integrals of the revenue curve against uniform order statistics (corrected: VCG clause for m < n or R(1) = 0)
-- statement:
--   **Lemma 4.4.** Sell $m\ge1$ units of an identical item to $n$ buyers whose values are i.i.d. from a valuation distribution $F$ with revenue curve $R$.
--
--   1. If $m<n$, or $m=n$ and $R(1)=0$, the expected revenue of the VCG Auction is
--   $$\mathrm{RevVCG}_{m:n}(F)=n\int_0^1R(q)\,\eta_{m:n-1}(q)\,dq.$$
--   2. If $m\le n$, then for every monopoly reserve $r^*$, with monopoly quantile $q^*=1-F(r^*)$, the Bayesian-Optimal Mechanism with reserve $r^*$ earns
--   $$\mathrm{RevOPT}_{m:n}(F)=n\int_0^1R(\min\{q,q^*\})\,\eta_{m:n-1}(q)\,dq.$$
--
--   Here $\eta_{m:n-1}(q)\,dq$ is the order-statistic law, with the proof's convention $\eta_{n:n-1}=\delta_1$ when $m=n$, so that the second formula then reads $n\,R(q^*)$. The integrals are lower integrals in $[0,\infty]$.
--
--   Differences from the source:
--   - generalization: values i.i.d. from a regular distribution F (with a density) → every valuation distribution: a probability measure on [0,∞), atoms allowed, no regularity; reason: both identities follow from the quantile representation V = F^{-1}(1−U) and n·q·η_{m:n−1}(q) = m·η_{m+1:n}(q), which use no regularity; specializing to regular F gives the printed lemma
--   - generalization: the VCG identity for m ≤ n (the model's n ≥ m) → the VCG clause's hypothesis `m < n ∨ R(1) = 0` also admits m > n when R(1) = 0; reason: there both sides are 0 (no (m+1)-th value, so RevVCG_{m:n} = 0, and η_{m:n−1} = δ_1 gives n·R(1) = 0); every source instance m < n is kept
--   - correction: RevVCG_{m:n}(F) = n ∫ R(q) η_{m:n−1}(q) dq for every m ≤ n, with η_{n:n−1} = δ_1 at m = n (proof, p. 19) → the VCG identity for m < n, and for m = n exactly when R(1) = 0; reason: at m = n there is no (n+1)-th value, so the VCG price and revenue are 0, while the δ_1 convention gives n·R(1) = n·(least support point): counterexample F = δ_1 (point mass at 1, regular and MHR), m = n = 1: RevVCG_{1:1} = 0 ≠ 1 = 1·R(1). Excluded cases: m = n with R(1) > 0 only, exactly the cases where the printed identity fails; the paper applies the VCG identity only with n + k > m buyers (k ≥ 1)
--   - reading: m units (m ∈ ℕ), "any monopoly reserve r* and its corresponding monopoly quantile q*" → 1 ≤ m; the OPT identity for every r with IsMonopolyReserve μ r and q* = 1 − F(r) = Pr[x ≥ r], about the mechanism with that reserve (revOPTWith m n μ r); reason: η_{0:N} is undefined; the corresponding quantile of a reserve price r is the probability of a value ≥ r under the paper's convention F(v) = Pr[x < v]
--   - encoding: real integrals ∫_0^1 … η_{m:n−1}(q) dq; R(0) = lim_{q→0+} R(q) → lower integrals in ℝ≥0∞ against orderStatLaw m (n−1); R is ℝ≥0∞-valued with R(0) = limsup; reason: all integrands are non-negative; the limsup is the limit whenever it exists, and R(0) only enters when q* = 0
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 4.4, p. 19

import Mathlib
import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
import Definitions.hex_10.hex_4a.Def_BKMultiUnit_revenueCurve
import Definitions.hex_6a.hex_1c.Def_BKMultiUnit_IsMonopolyReserve
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
import Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Lemma 4.4** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma 4.4, p. 19 (PDF p. 19)). Selling
`m` units to `n` buyers with i.i.d. values from `F`:
`RevVCG_{m:n}(F) = n · ∫_0^1 R(q) · η_{m:n−1}(q) dq`, and for any monopoly reserve `r*` with
monopoly quantile `q*`, `RevOPT_{m:n}(F) = n · ∫_0^1 R(min{q, q*}) · η_{m:n−1}(q) dq`.

Formalization Note. `∫ … η_{m:n−1}(q) dq` is the integral against `orderStatLaw m (n − 1)`, which is
the density `η_{m:n−1}` on `[0, 1]` for `m ≤ n − 1` and the proof's convention `δ_1` for `m = n`.
The VCG identity is stated for `m < n`, and at `m = n` exactly when `R(1) = 0`: at `m = n` the VCG
price (the nonexistent `(n+1)`-th value) is `0`, while the `δ_1` convention gives `n · R(1)`, which is
`n` times the least support point (e.g. `F = δ_1`, `m = n = 1`: revenue `0`, formula `1`); so the
printed identity at `m = n` holds iff `R(1) = 0`, and only the cases with `R(1) ≠ 0` are excluded. The OPT identity is stated for every `m ≤ n` and every monopoly reserve `r`
(`revOPTWith m n μ r`), with `q* = 1 − F(r) = Pr[x ≥ r]`. Both identities are stated for every
valuation distribution (the paper says "regular"); `1 ≤ m`. Values in `ℝ≥0∞` (lower integrals). -/
theorem lemma_4_4 (μ : Measure ℝ) (hμ : IsValueDist μ) (m n : ℕ) (hm : 1 ≤ m) :
    (m < n ∨ revenueCurve μ 1 = 0 → revVCG m n μ =
        (n : ℝ≥0∞) * ∫⁻ q, revenueCurve μ q ∂(orderStatLaw m (n - 1))) ∧
      (m ≤ n → ∀ r : ℝ, IsMonopolyReserve μ r →
        revOPTWith m n μ r = (n : ℝ≥0∞) *
          ∫⁻ q, revenueCurve μ (min q (1 - cdfLeft μ r)) ∂(orderStatLaw m (n - 1))) := by sorry

end BKMultiUnit
