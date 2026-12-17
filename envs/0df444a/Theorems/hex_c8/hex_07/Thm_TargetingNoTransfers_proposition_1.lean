-- Prove2me | Theorems.hex_c8.hex_07.Thm_TargetingNoTransfers_proposition_1
-- name    : TargetingNoTransfers.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:30.256284+00:00
-- url     : https://prove2.me/theorems/c80772c0-4dbd-5277-9a50-d08fe6d3541c
-- title:
--   Proposition 1 — under scarce supply the probability constraint Σ_i y_i(v) ≤ 1 is slack
-- statement:
--   In the model of Section 3 there is $\bar\eta>0$ such that for every $\eta\in(0,\bar\eta]$ and every allocation rule $y:V\to\mathbb R^N_+$ feasible with supplies $\eta s$ ((IC) for all $v,v'\in V$ and $\int y\,dF\le\eta s$), the probability constraint (P) is slack at every $v\in V$: $\sum_iy_i(v)<1$.
--
--   Differences from the source:
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 1, p. 6

import Mathlib
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 1** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 1, p. 6). In the model augmented with the probability
constraint (P) `∑_i y_i(v) ≤ 1`, there is `η̄ > 0` such that for every `η ∈ (0, η̄]` and every
allocation rule `y : V → ℝ^N_+` feasible with supplies `ηs`, constraint (P) is slack for all
`v ∈ V`: `∑_i y_i(v) < 1`.

**Formalization Note.** The Section 3 model (`IsValueModel`, `N ≥ 2`, `s ≫ 0`); feasibility with
supplies `ηs` is (IC) for all `v, v' ∈ V` and (S) with `ηs`. No density assumption is used.
-/
theorem proposition_1 {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) (s : Pt N) (hN : 2 ≤ N)
    (hF : IsValueModel V F) (hs : ∀ i, 0 < s i) :
    ∃ ηbar : ℝ, 0 < ηbar ∧ ∀ η : ℝ, 0 < η → η ≤ ηbar →
      ∀ y : Pt N → Pt N, FeasibleOrig V F (η • s) y → ∀ v ∈ V, ∑ i, y v i < 1 := by sorry

end TargetingNoTransfers
