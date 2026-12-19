-- Prove2me | Theorems.hex_b3.hex_9b.Thm_ConstructiveBundling_theorem_7
-- name    : ConstructiveBundling.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:01.472804+00:00
-- url     : https://prove2.me/theorems/b39be83e-a2bf-5a79-957a-5f84dea89fa2
-- title:
--   Theorem 7 — pure bundling when the grand bundle has the largest sold-alone quantity
-- statement:
--   Suppose Assumptions 1, 2 and $\{b^*\} = \arg\max_{b \in B} v(b, \overline t)$ hold. If $Q(b^*) \ge Q(b)$ for every non-empty $b \ne b^*$, then $\{\emptyset, b^*\}$ is the minimal optimal menu. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: Definition 5: Q(b) = 1 − F(t_b) with ϕ(b, t_b) = 0 → Q with Q(b) = 1 − F(t_b) for every non-empty b, where t_b is the unique zero of ϕ(b, ·) in T; Q(∅) unconstrained; reason: the definition presupposes that t_b exists and is unique (p. 16, uniqueness under strict single-crossing); Q(∅) is undefined since ϕ(∅, ·) ≡ 0
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
--   - generalization: Q(b*) ≥ max_{b≠b*} Q(b) → Q(b*) ≥ Q(b) for every non-empty b ≠ b*; reason: Q(∅) is undefined in the paper; the Lean hypothesis omits the constraint involving Q(∅), so it covers the printed statement under any value of Q(∅)
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 7, p. 23, PDF p. 25

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree

namespace ConstructiveBundling

/-- **Theorem 7** (arXiv:2502.07863v4, Theorem 7, p. 23). Suppose Assumptions 1, 2, and the assumption that
`{b*} = argmax_{b∈B} v(b, t̄)` hold. If `Q(b*) ≥ max_{b≠b*} Q(b)`, then `{∅, b*}` is the minimal optimal
menu. The maximum ranges over the non-empty `b ≠ b*` (on which `Q` is defined). "The minimal optimal
menu": `{∅, b*}` is a minimal optimal menu of (MP) and every minimal optimal menu equals it. The
standing assumptions of Section 2 are in force. -/
theorem theorem_7 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (hstar : ∀ b : Bundle n, b ≠ Finset.univ → v b thi < v Finset.univ thi)
    (Q : Bundle n → ℝ) (hQ : IsSoldAloneQuantity tlo thi f v Q) (hQstar : ∀ b : Bundle n, b ≠ ∅ → b ≠ Finset.univ → Q b ≤ Q Finset.univ) :
    IsMinimalOptimalMenuMP tlo thi f v {∅, Finset.univ} ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M → M = {∅, Finset.univ} := by sorry

end ConstructiveBundling
