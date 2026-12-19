-- Prove2me | Theorems.hex_d3.hex_4d.Thm_ConstructiveBundling_proposition_9
-- name    : ConstructiveBundling.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:34.680487+00:00
-- url     : https://prove2.me/theorems/d34d6093-4961-5e94-94e7-8bf6d053cbd1
-- title:
--   Proposition 9 — distribution-robust pure bundling
-- statement:
--   Assume $v(b,t) \le v(b^*,t)$ for all $b \in B$, $t \in T$. If $v(b,t)/v(b^*,t)$ is nondecreasing in $t$ for all $b$, then pure bundling is optimal for all distributions under which $\varphi$ satisfies Assumption 1: for every continuous positive density $f$ on $T$ for which (S1), (S2) and Assumption 1 hold, $\{\emptyset, b^*\}$ is a minimal optimal menu of (MP). The value function is $C^1$ with $v(\emptyset, \cdot) = 0$.
--
--   Differences from the source:
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "for all distributions under which ϕ satisfies Assumption …" → for every f with IsTypeDensity, (S1), (S2) and the listed assumptions for the resulting ϕ; reason: the hypotheses on v are distribution-free; the standing (S1), (S2) depend on f
--   - reading: "pure bundling is optimal" → {∅, b*} is a minimal optimal menu of (MP); reason: the last line of the proof
--   - encoding: the ratio v(b, t)/v(b*, t) → hypothesis v(b*, t) > 0 on T; reason: v(b*, t) ≥ v(∅, t) = 0, so this excludes only the points where the printed ratio is undefined
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 9, OA p. 9, PDF p. 55

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism

namespace ConstructiveBundling

/-- **Proposition 9** (arXiv:2502.07863v4, Proposition 9, OA p. 9). Assume that `v(b, t) ≤ v(b*, t)` for all
`b ∈ B`, `t ∈ T`. If `v(b, t)/v(b*, t)` is nondecreasing in `t` for all `b`, then pure bundling is
optimal for all distributions under which `ϕ` satisfies Assumption 1: for every continuous positive
density `f` on `T` for which the standing (S1), (S2) and Assumption 1 hold, `{∅, b*}` is a minimal
optimal menu of (MP).

**Formalization Note** The ratio is defined only where `v(b*, t) ≠ 0`; since `v(b*, t) ≥ v(∅, t) = 0`,
this is `v(b*, t) > 0` on `T`, stated as a hypothesis. -/
theorem proposition_9 {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) (hv : IsValuation tlo thi v)
    (hmax : ∀ b : Bundle n, ∀ t ∈ (typeSpace tlo thi), v b t ≤ v Finset.univ t)
    (hpos : ∀ t ∈ (typeSpace tlo thi), 0 < v Finset.univ t)
    (hratio : ∀ b : Bundle n, MonotoneOn (fun t => v b t / v Finset.univ t) (typeSpace tlo thi)) :
    ∀ f : ℝ → ℝ, IsTypeDensity tlo thi f → DistinctVirtualValues tlo thi f v →
      NegativeAtBottom tlo thi f v → Assumption1 tlo thi f v →
        IsMinimalOptimalMenuMP tlo thi f v {∅, Finset.univ} := by sorry

end ConstructiveBundling
