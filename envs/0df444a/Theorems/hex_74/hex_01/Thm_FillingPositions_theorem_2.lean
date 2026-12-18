-- Prove2me | Theorems.hex_74.hex_01.Thm_FillingPositions_theorem_2
-- name    : FillingPositions.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:28:31.57112+00:00
-- url     : https://prove2.me/theorems/74013aa2-2700-5076-a665-6abbad0e6c5a
-- title:
--   Theorem 2 — partial converse: if 1/F is not convex, some agent mass makes every common lottery suboptimal
-- statement:
--   Suppose $1/F$ is not convex on $\Theta$, $g(x_k)>0$ for all $k$, and $V$ is strictly increasing (and, as every designer objective, upper semicontinuous) on $\mathbb R^N_+$. Then there is an agent mass $D>0$ such that for every feasible common lottery $c$ some feasible mechanism $a$ has $V(s(c))<V(s(a))$; that is, no common lottery is optimal.
--
--   Differences from the source:
--   - reading: no common lottery is optimal → every feasible common lottery is strictly beaten in V by some feasible mechanism; reason: equivalent to: no common lottery is feasible and maximal
--   - reading: V strictly increasing → strict monotonicity on ℝ^N_+ for the componentwise order; reason: not defined in print
--   - reading: any designer objective V (standing assumption: upper semicontinuous, p. 7) → V upper semicontinuous on ℝ^N_+; reason: the paper's standing assumption on V; the proof (A.4, p. 37) starts from the optimal common lottery, whose existence it provides (fn 23)
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Theorem 2, p. 16

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Theorem 2** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Theorem 2, p. 16). Suppose `1/F` is not convex and `g` has full support.
If the designer objective `V` is strictly increasing, there exists `D` such that no common
lottery is optimal.

**Formalization Note.** "No common lottery is optimal" is: every feasible common lottery `c` is
strictly beaten by some feasible mechanism, `V(s(c)) < V(s(a))`. "Strictly increasing" is strict
monotonicity on `ℝ^N_+`. `V` is upper semicontinuous on `ℝ^N_+`, the paper's standing assumption
on every designer objective (p. 7); the proof (A.4, p. 37) starts from "the optimal common
lottery", whose existence that assumption provides (fn 23). `D > 0` is the standing assumption on
the agent mass; the paper chooses `D` in an unspecified intermediate interval (fn 43), and the
statement only asserts existence. -/
theorem theorem_2 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hnc : ¬ ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) (hgpos : ∀ k, 0 < g k)
    (V : (Fin N → ℝ) → ℝ) (hVusc : UpperSemicontinuousOn V (nonnegOrthant N))
    (hV : StrictlyIncreasingOnOrthant V) :
    ∃ D : ℝ, 0 < D ∧ ∀ c : Mechanism N, IsFeasible f g D c → IsCommonLottery c →
      ∃ a : Mechanism N, IsFeasible f g D a ∧ V (acceptedMass f D c) < V (acceptedMass f D a) := by sorry

end FillingPositions
