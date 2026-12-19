-- Prove2me | Theorems.hex_5e.hex_da.Thm_ConstructiveBundling_theorem_6
-- name    : ConstructiveBundling.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:58.507854+00:00
-- url     : https://prove2.me/theorems/5eda134b-8748-5464-81aa-3d694be60e3d
-- title:
--   Theorem 6 — the upper-envelope reduction on a class $B'$
-- statement:
--   If there is $B' \subseteq B$ such that (1) for any $b, b' \in B'$, $\varphi(b,t) - \varphi(b',t)$ is single-crossing and $v(b,t) - v(b',t)$ is monotonic in $t$, and (2) $\arg\max_{b \in B} \varphi(b,t) \subseteq B'$ for every $t$, then the set of minimal optimal menus of (MP) equals the set of minimal optimal menus of (UE), and every minimal optimal menu is a subset of $B'$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - encoding: menu of (UE): a set of bundles obtained by picking a bundle from argmax_b ϕ(b, t) for each t → M ⊆ B containing a maximizer of ϕ(·, t) for every t ∈ T; reason: the minimal such sets are exactly the minimal ranges of argmax selections
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 6, p. 22, PDF p. 24

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope

namespace ConstructiveBundling

/-- **Theorem 6** (arXiv:2502.07863v4, Theorem 6, p. 22). If there exists `B′ ⊆ B` such that
(1) for any `b, b′ ∈ B′`, (i) `ϕ(b, t) − ϕ(b′, t)` is single-crossing in `t` and (ii) `v(b, t) − v(b′, t)`
is monotonic in `t`, and (2) for any `t`, `argmax_{b∈B} ϕ(b, t) ⊆ B′`, then the set of minimal optimal
menus of problem (MP) is the set of minimal optimal menus of problem (UE). In particular, every minimal
optimal menu is a subset of `B′`. The standing assumptions of Section 2 are in force. -/
theorem theorem_6 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (B' : Finset (Bundle n))
    (h1 : ∀ b ∈ B', ∀ b' ∈ B',
      SingleCrossingOn (fun t => virtualValue tlo thi f v b t - virtualValue tlo thi f v b' t) (typeSpace tlo thi) ∧
        MonotonicOn (fun t => v b t - v b' t) (typeSpace tlo thi))
    (h2 : ∀ t ∈ (typeSpace tlo thi), ∀ b : Bundle n, IsVirtualMaximizer tlo thi f v b t → b ∈ B') :
    {M : Finset (Bundle n) | IsMinimalOptimalMenuMP tlo thi f v M} = {M : Finset (Bundle n) | IsMinimalOptimalMenuUE tlo thi f v M} ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M → M ⊆ B' := by sorry

end ConstructiveBundling
