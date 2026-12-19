-- Prove2me | Theorems.hex_5b.hex_cd.Thm_RobustTechReg_fact_static
-- name    : RobustTechReg.fact_static
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:09.644552+00:00
-- url     : https://prove2.me/theorems/5bcdee45-800e-520e-90fb-bda73f11f39c
-- title:
--   Fact (Online Appendix VII) — $l^*_V$ is strictly increasing on the relevant beliefs (corrected)
-- statement:
--   **Fact.** For a continuous technology space $[0,L]$, $l^*_V$ is strictly increasing over those beliefs $\mu\in[\underline\mu,1]$ for which $l^*_V(\mu)\in(0,L)$ and $\partial v(0,l^*_V(\mu))/\partial l<0$.
--
--   Differences from the source:
--   - correction: "l*_V is strictly increasing over the interval [µ̲, L]" → strictly increasing on {µ ∈ [µ̲, 1] : l*_V(µ) ∈ (0,L) and v(0,·)'(l*_V(µ)) < 0}, for L = [0,L]; reason: the interval mixes a belief with the top level (beliefs end at 1); the claim fails at corner optima and on discrete technology spaces, while the paper's first-order-condition calculation applies exactly at interior optima with nonzero bad-state derivative. Excluded: only the corner, discrete, or degenerate points where the printed conclusion is false or its calculation is undefined
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix VII, Fact, p. 27

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_12.hex_93.Def_RobustTechReg_staticTax

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Fact** (arXiv:2408.17398v2, Online Appendix VII, p. OA-27; corrected). `l*_V` is strictly
increasing over the beliefs `µ ∈ [µ̲, 1]` at which the principal's static optimum is interior
and `v(0,·)` has strictly negative derivative, for a continuous technology space `[0,L]`.

**Formalization Note** The printed interval `[µ̲, L]` mixes a belief with the top technology level;
beliefs range over `[µ̲, 1]` (the inverse `(l*_V)^{−1}` is then used on `[0, L]`). On `[µ̲, 1]` the
printed claim fails at corners: with `L = [0,1]`, `v(1,l) = l`, `v(0,l) = −l`, `l*_V(µ) = 1` for all
`µ ≥ µ̲ = 1/2`; and for a discrete `L`, `l*_V` is a step function. The first-order-condition argument of
the proof needs an interval, an interior optimum and a nonzero bad-state derivative. The Lean
domain records those conditions pointwise instead of imposing them at unused levels. -/
theorem fact_static (L : TechSpace) (Lbar : ℝ) (hLbar : 0 < Lbar) (hL : L.carrier = Set.Icc 0 Lbar)
    (v : StatePayoff) (hv : IsPrincipalPayoff v) :
    StrictMonoOn (staticOpt v L) {μ | μ ∈ Set.Icc (lowBelief v L) 1 ∧
      staticOpt v L μ ∈ Set.Ioo (0 : ℝ) Lbar ∧ deriv v.bad (staticOpt v L μ) < 0} := by sorry

end RobustTechReg
