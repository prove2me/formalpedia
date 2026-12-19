-- Prove2me | Theorems.hex_53.hex_12.Thm_ConstructiveBundling_proposition_13
-- name    : ConstructiveBundling.proposition_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:29.069158+00:00
-- url     : https://prove2.me/theorems/5312add7-275d-5412-a19b-190438625f4f
-- title:
--   Proposition 13 — monotone bundle-versus-lottery differences imply MD⋆
-- statement:
--   If for any $b \in B$ and $a \in \Delta(B)$, $\varphi(b,t) - \varphi(a,t)$ is monotonic in $t$, then for any $a, a' \in \Delta(B)$, $\varphi(a,t) - \varphi(a',t)$ is monotonic in $t$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 13, OA p. 25, PDF p. 71

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

namespace ConstructiveBundling

/-- **Proposition 13** (arXiv:2502.07863v4, Proposition 13, OA p. 25). If for any `b ∈ B`, `a ∈ ∆(B)`,
`ϕ(b, t) − ϕ(a, t)` is monotonic in `t`, then for any `a, a′ ∈ ∆(B)`, `ϕ(a, t) − ϕ(a′, t)` is monotonic
in `t` (Assumption 3). The standing assumptions of Section 2 are in force. -/
theorem proposition_13 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (h : ∀ b : Bundle n, ∀ a ∈ stdSimplex ℝ (Bundle n),
      MonotonicOn (fun t => virtualValue tlo thi f v b t - lotteryVirtualValue tlo thi f v a t) (typeSpace tlo thi)) :
    Assumption3 tlo thi f v := by sorry

end ConstructiveBundling
