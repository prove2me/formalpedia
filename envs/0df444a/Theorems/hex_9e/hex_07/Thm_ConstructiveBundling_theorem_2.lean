-- Prove2me | Theorems.hex_9e.hex_07.Thm_ConstructiveBundling_theorem_2
-- name    : ConstructiveBundling.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:07.918566+00:00
-- url     : https://prove2.me/theorems/9e074da4-2db5-50c7-bd4d-cb2e3fdb35ac
-- title:
--   Theorem 2 — Algorithm 1 outputs the minimal optimal menu of (MP)
-- statement:
--   Suppose Assumptions 1 and 2 hold. The output of Algorithm 1 (run on $B$ with the endpoint values $\varphi(\cdot, \overline t)$ and $\varphi(\cdot, \underline t)$) is the minimal optimal menu of the monopolist's problem (MP): it is a minimal optimal menu, and every minimal optimal menu equals it. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 2, p. 12, PDF p. 14

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_ce.hex_b0.Def_ConstructiveBundling_Algorithm

namespace ConstructiveBundling

/-- **Theorem 2** (arXiv:2502.07863v4, Theorem 2, p. 12). Suppose Assumptions 1 and 2 hold. The output of
Algorithm 1, run on `B` with the endpoint values `ϕ(·, t̄)` and `ϕ(·, t̲)`, is the minimal optimal menu
for the monopolist's problem (MP): it is a minimal optimal menu of (MP), and every minimal optimal menu
of (MP) equals it. The standing assumptions of Section 2 are in force. -/
theorem theorem_2 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v) :
    IsMinimalOptimalMenuMP tlo thi f v (algorithm1 (fun b => virtualValue tlo thi f v b thi) (fun b => virtualValue tlo thi f v b tlo)) ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M →
        M = algorithm1 (fun b => virtualValue tlo thi f v b thi) (fun b => virtualValue tlo thi f v b tlo) := by sorry

end ConstructiveBundling
