-- Prove2me | Theorems.hex_b4.hex_15.Thm_ConstructiveBundling_theorem_1
-- name    : ConstructiveBundling.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:27.665175+00:00
-- url     : https://prove2.me/theorems/b41531b4-8a36-5e60-9d41-b48de7128d8f
-- title:
--   Theorem 1 — the minimal optimal menus of (MP) are those of (UE)
-- statement:
--   Suppose Assumption 1 holds. The set of minimal optimal menus of the monopolist's problem (MP) equals the set of minimal optimal menus of the pointwise problem (UE) $E[\max_{b \in B} \varphi(b,t)]$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - encoding: menu of (UE): a set of bundles obtained by picking a bundle from argmax_b ϕ(b, t) for each t → M ⊆ B containing a maximizer of ϕ(·, t) for every t ∈ T; reason: the minimal such sets are exactly the minimal ranges of argmax selections
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 1, p. 7, PDF p. 9

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope

namespace ConstructiveBundling

/-- **Theorem 1** (arXiv:2502.07863v4, Theorem 1, p. 7). Suppose Assumption 1 holds. The set of minimal
optimal menus of problem (MP) is the set of minimal optimal menus of problem (UE). The standing
assumptions of Section 2 (density, `C¹` values with `v(∅, ·) = 0`, (S1), (S2)) are in force. -/
theorem theorem_1 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) :
    {M : Finset (Bundle n) | IsMinimalOptimalMenuMP tlo thi f v M} = {M : Finset (Bundle n) | IsMinimalOptimalMenuUE tlo thi f v M} := by sorry

end ConstructiveBundling
