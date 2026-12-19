-- Prove2me | Theorems.hex_cd.hex_6f.Thm_ConstructiveBundling_theorem_9
-- name    : ConstructiveBundling.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:31.260219+00:00
-- url     : https://prove2.me/theorems/cd6f241a-19cf-54f8-b191-0e4b189353d8
-- title:
--   Theorem 9 — distribution-robust chain menu (corrected: ratio conditions from $i \ge 2$ and $i \ge 3$)
-- statement:
--   Assume $v(b,t) \le v(b^*,t)$ for all $b, t$. Let $b_1 = \emptyset, b_2, \dots, b_l$ with $v(b_1,\overline t) < \dots < v(b_l,\overline t) < v(b^*,\overline t)$ and $b_{l+1} := b^*$, such that (i) $v(b,t)/v(b^*,t)$ is nondecreasing for every $b \notin \{b_1,\dots,b_l\}$; (ii) $v(b_i,t)/v(b_{i+1},t)$ is strictly decreasing for $i \in \{2,\dots,l\}$; (iii) $(v(b_{i-1},t) - v(b_{i+1},t))/v(b_i,t)$ is strictly increasing for $i \in \{3,\dots,l\}$. Then for every continuous positive density with (S1), (S2) and Assumptions 1, 2, 4, 5, $\{b_1,\dots,b_l,b^*\}$ is the minimal optimal menu of (MP). The value function is $C^1$ with $v(\emptyset, \cdot) = 0$.
--
--   Differences from the source:
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "for all distributions under which ϕ satisfies Assumption …" → for every f with IsTypeDensity, (S1), (S2) and the listed assumptions for the resulting ϕ; reason: the hypotheses on v are distribution-free; the standing (S1), (S2) depend on f
--   - reading: Assumption 5 with ϕ_t(b1, t) ≤ ϕ_t(b2, t) → ϕ(b1, ·) − ϕ(b2, ·) nonincreasing on T; reason: the paper's own "i.e." restatement; no differentiability of ϕ needed
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
--   - correction: second bullet for i ∈ {1, …, l}, third bullet for i ∈ {2, …, l} → second bullet for i ∈ {2, …, l}, third bullet for i ∈ {3, …, l}; reason: with b_1 = ∅ the printed hypotheses cannot hold: v(b_1, t)/v(b_2, t) ≡ 0 is never strictly decreasing, and at i = 2 the third bullet (−v(b_3, t)/v(b_2, t) strictly increasing) contradicts the second (v(b_2, t)/v(b_3, t) strictly decreasing). The printed index ranges fit a list starting at the first non-empty bundle (the l = 1 remark on OA p. 13 and the proof's neighbour tests with ∅ below the list), so both ranges start one index later. See DISPROOF.md
--   - encoding: the ratios v(b, t)/v(b*, t), v(b_i, t)/v(b_{i+1}, t), (v(b_{i−1}, t) − v(b_{i+1}, t))/v(b_i, t) → hypotheses v(b*, t) ≠ 0 and v(b_i, t) ≠ 0 (2 ≤ i ≤ l) on T; reason: excludes only points where a printed ratio is undefined
--   - encoding: b_1, …, b_l and b_{l+1} := b* → bs : ℕ → B on indices 1, …, l, with (if i + 1 ≤ l then bs (i + 1) else b*) for b_{i+1}; reason: the same list
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 9, OA p. 12, PDF p. 58

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism

namespace ConstructiveBundling

/-- **Theorem 9** (arXiv:2502.07863v4, Theorem 9, OA p. 12; corrected). Assume `v(b, t) ≤ v(b*, t)` for all
`b ∈ B`, `t ∈ T`. If there exist `b₁, …, b_l ∈ B` with `v(b₁, t̄) < v(b₂, t̄) < ⋯ < v(b_l, t̄) < v(b*, t̄)`,
`b₁ = ∅`, and
• for all `b ∉ {b₁, …, b_l}`, `v(b, t)/v(b*, t)` is nondecreasing in `t`,
• for all `i ∈ {2, …, l}`, `v(bᵢ, t)/v(b_{i+1}, t)` is strictly decreasing in `t`,
• for all `i ∈ {3, …, l}`, `(v(b_{i−1}, t) − v(b_{i+1}, t))/v(bᵢ, t)` is strictly increasing in `t`,
(with `b_{l+1} := b*`), then `{b₁, …, b_l, b*}` is the minimal optimal menu for all distributions under
which `ϕ` satisfies Assumptions 1, 2, 4 and 5.

**Formalization Note** Correction: the printed second bullet ranges over `i ∈ {1, …, l}` and the third
over `i ∈ {2, …, l}`. With `b₁ = ∅` both are unsatisfiable at their first index: `v(b₁, t)/v(b₂, t) ≡ 0`
is not strictly decreasing, and at `i = 2` the third bullet says `−v(b₃, t)/v(b₂, t)` is strictly
increasing, contradicting the second bullet at `i = 2` (`v(b₂, t)/v(b₃, t)` strictly decreasing). So the
printed theorem is vacuous. The paper's index ranges fit a list whose first entry is the first
non-empty bundle (its `l = 1` remark, OA p. 13, and its proof, which tests each `bᵢ` against its
neighbours with `∅` below the list). Both ranges therefore start one index later here: the second bullet
for `i ∈ {2, …, l}`, the third for `i ∈ {3, …, l}`.
The bundles are `bs 1, …, bs l`. The ratios are defined only where their denominators are non-zero:
`v(b*, t) ≠ 0` and `v(bᵢ, t) ≠ 0` for `2 ≤ i ≤ l` on `T` are hypotheses. "The minimal optimal menu":
for every continuous positive density with (S1), (S2) and Assumptions 1, 2, 4, 5, the menu is a minimal
optimal menu of (MP) and every minimal optimal menu equals it. -/
theorem theorem_9 {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) (hv : IsValuation tlo thi v)
    (hmax : ∀ b : Bundle n, ∀ t ∈ (typeSpace tlo thi), v b t ≤ v Finset.univ t)
    (l : ℕ) (hl : 1 ≤ l) (bs : ℕ → Bundle n) (hb1 : bs 1 = ∅)
    (hord : ∀ i : ℕ, 1 ≤ i → i ≤ l → v (bs i) thi < v (if i + 1 ≤ l then bs (i + 1) else Finset.univ) thi)
    (hne : ∀ t ∈ (typeSpace tlo thi), v Finset.univ t ≠ 0)
    (hne' : ∀ i : ℕ, 2 ≤ i → i ≤ l → ∀ t ∈ (typeSpace tlo thi), v (bs i) t ≠ 0)
    (h1 : ∀ b : Bundle n, (∀ i : ℕ, 1 ≤ i → i ≤ l → b ≠ bs i) →
      MonotoneOn (fun t => v b t / v Finset.univ t) (typeSpace tlo thi))
    (h2 : ∀ i : ℕ, 2 ≤ i → i ≤ l →
      StrictAntiOn (fun t => v (bs i) t / v (if i + 1 ≤ l then bs (i + 1) else Finset.univ) t) (typeSpace tlo thi))
    (h3 : ∀ i : ℕ, 3 ≤ i → i ≤ l →
      StrictMonoOn (fun t => (v (bs (i - 1)) t - v (if i + 1 ≤ l then bs (i + 1) else Finset.univ) t) / v (bs i) t) (typeSpace tlo thi)) :
    ∀ f : ℝ → ℝ, IsTypeDensity tlo thi f → DistinctVirtualValues tlo thi f v →
      NegativeAtBottom tlo thi f v → Assumption1 tlo thi f v → Assumption2 tlo thi f v →
        Assumption4 tlo thi f v → Assumption5 tlo thi f v →
          IsMinimalOptimalMenuMP tlo thi f v (insert Finset.univ ((Finset.Icc 1 l).image bs)) ∧
            ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M →
              M = insert Finset.univ ((Finset.Icc 1 l).image bs) := by sorry

end ConstructiveBundling
