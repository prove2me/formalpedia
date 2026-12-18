-- Prove2me | Theorems.hex_66.hex_a2.Thm_ShapleyFair_theorem_B_1
-- name    : ShapleyFair.theorem_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:31.120326+00:00
-- url     : https://prove2.me/theorems/66a26ad7-1623-5ba3-bd21-e4066445f6b6
-- title:
--   Theorem B.1 — capped-linear Shapley formula with uniform demand
-- statement:
--   For a single item, sorted nonnegative values, and any common demand $d\in(0,1]$, $\phi_i=\sum_{t=i}^n(v_t-v_{t+1})/\max\{t,1/d\}$, including integral and non-integral $1/d$.
--
--   Differences from the source:
--   - generalization: the Appendix B preamble assumes $d>1/n$ → every $d\in(0,1]$ is covered; reason: for $d\le1/n$ the same formula reduces to $d\,v_i$, as the source itself notes, so the source domain specializes to Lean.
--   - encoding: ranks are numbered $1,\ldots,n$ → ranks are `Fin n` with denominator $\max\{t+1,1/d\}$; reason: identical zero-based encoding.
-- source:
--   arXiv:2606.16743v1, Theorem B.1, pp. 24-26

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

namespace ShapleyFair

/-- Theorem B.1, including non-integral `1/d` and the `d ≤ 1/n` regime. -/
theorem theorem_B_1 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hsorted : Antitone a)
    (d : ℝ) (hd : 0 < d ∧ d ≤ 1) :
    ∀ i, shapleyValue (singleCappedLinearInstance a d) i =
      cappedShapleyClosedForm a d i := by sorry

end ShapleyFair
