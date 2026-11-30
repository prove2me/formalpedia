-- Prove2me | Theorems.hex_8d.hex_20.Thm_MetricTSPSublinear_claim_8_13_accounting
-- name    : MetricTSPSublinear.claim_8_13_accounting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:55:03.125534+00:00
-- url     : https://prove2.me/theorems/8d20e4a6-1ce2-5dda-8986-3a6a6be4398e
-- title:
--   Claim 8.13: $\sum A_P\ge w_T(T\setminus H)+(1-1/\lambda)A_H-2D_U-n\sigma$ (accounting)
-- statement:
--   The weight accounting in the proof of **Claim 8.13** of Azarmehr–Behnezhad, which shows
--   $$\sum_{P\text{ contracted}}A_P\ \ge\ w_T(T\setminus H)+\Bigl(1-\frac1\lambda\Bigr)A_H-2D_U-n\sigma .$$
--   The paper builds feasible fragment shortenings in four steps: clamp each fragment edge to $\min\{w_{t_F}(e),w_U(e)\}$; shorten paths at boundary MST edges $(v,x)$, which "costs at most $w_T(v,x)-w_U(v,x)$" per endpoint; "multiply all local edge weights inside $H$ by $1-1/\lambda$"; and "restore all edges outside $H$ to their weights in $U$". It then notes that "these three classes of edges are disjoint, so their total charge is at most $2D_U$", and that rounding the local optima "loses at most $n\sigma$".
--
--   **Setting.**
--
--   1. $E$ is the MST edge set. Inside it are three pairwise disjoint classes: the fragment edges $F$ inside $H$, the boundary edges $B_d$ joining a fragment to a vertex outside it, and the edges $O=T\setminus H$ outside $H$.
--   2. $w_T$ are the MST weights and $w_U\le w_T$ the rounded weights of $U$, so $D_U=\sum_{e\in E}(w_T(e)-w_U(e))$.
--   3. $a(e)=w_{t_F}(e)\le w_T(e)$ is the weight the optimal fragment shortenings assign to $e\in F$, so $A_H=\sum_{e\in F}a(e)$.
--   4. $\lambda\ge1$, and $K\ge0$ is the total cost of the endpoint corrections, with $K\le\sum_{e\in B_d}2\,(w_T(e)-w_U(e))$.
--   5. The constructed shortenings, of total weight
--   $$\Bigl(1-\frac1\lambda\Bigr)\Bigl(\sum_{e\in F}\min\{a(e),w_U(e)\}-K\Bigr)+\sum_{e\in O}w_U(e),$$
--   are feasible, so the unrounded optimum $A^{\mathrm{opt}}$ is at least this. The rounded optimum satisfies $A^{\mathrm{disc}}\ge A^{\mathrm{opt}}-n\sigma$.
--
--   **Claim.**
--   $$A^{\mathrm{disc}}\ \ge\ \sum_{e\in O}w_T(e)+\Bigl(1-\frac1\lambda\Bigr)A_H-2D_U-n\sigma .$$
--
--   This is Claim 8.13. It feeds the cover-cost bound and Lemma 8.11 on contracted cells.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, proof of Claim 8.13, last paragraph (p.31)

import Mathlib

namespace MetricTSPSublinear

theorem claim_8_13_accounting {ι : Type} [DecidableEq ι] (E F Bd O : Finset ι)
    (hF : F ⊆ E) (hBd : Bd ⊆ E) (hO : O ⊆ E)
    (hFBd : Disjoint F Bd) (hFO : Disjoint F O) (hBdO : Disjoint Bd O)
    (wT wU a : ι → ℝ) (hU : ∀ e, wU e ≤ wT e) (ha : ∀ e, a e ≤ wT e)
    (lam : ℝ) (hlam : 1 ≤ lam) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : K ≤ ∑ e ∈ Bd, 2 * (wT e - wU e))
    (Aopt Adisc nσ : ℝ)
    (hopt : (1 - 1 / lam) * (∑ e ∈ F, min (a e) (wU e) - K) + ∑ e ∈ O, wU e ≤ Aopt)
    (hdisc : Aopt - nσ ≤ Adisc) :
    ∑ e ∈ O, wT e + (1 - 1 / lam) * ∑ e ∈ F, a e - 2 * ∑ e ∈ E, (wT e - wU e) - nσ ≤ Adisc := by sorry

end MetricTSPSublinear
