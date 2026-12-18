-- Prove2me | Theorems.hex_6e.hex_95.Thm_RobustTechReg_lemma_10
-- name    : RobustTechReg.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:17.461469+00:00
-- url     : https://prove2.me/theorems/6e95724a-568b-5205-bb98-867dc4b5f4ed
-- title:
--   Lemma 10 — (N*) has a direct and extremal solution (corrected: admissible weak-optimism path)
-- statement:
--   **Lemma 10.** With $U_\varphi=g\circ V$ for an increasing convex $g$ and prior $\mu_0\in[0,1]$, there exists $f\in E$ that solves (N*) — provided the weak-optimism path for $U_\varphi$ is nondecreasing and right-continuous.
--
--   Differences from the source:
--   - reading: "increasing convex g" → strictly increasing convex g; reason: as in Assumption 1 (see RobustTechReg.Setting)
--   - reading: µ*_{U_φ}(L) → the convention µ*_{U_φ}(L) = 1 (p. 75); reason: used for [OC-S] at the top level, where the extremal distributions put belief 1
--   - correction: Lemma stated in the proof of Theorem 4 (i) without further hypotheses → premise: the weak-optimism path of Definition 4 for U_φ = g ∘ V is nondecreasing and right-continuous; reason: the corrected hypothesis of Theorem 4 (i); when µ*_{U_φ}(l*_{U_φ}(µ₀)) < µ₀ (e.g. a discrete L with µ₀ strictly inside a step of l*_{U_φ}), [OC-S] excludes stopping with the prior at the agent's static optimum and the reduction of Step 1 breaks down. Excluded: those cases
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 10, p. 74

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 10** (arXiv:2408.17398v2, Lemma 10, p. 74; corrected: admissible weak-optimism path).
In the proof of Theorem 4 (i), with `U_φ = g ∘ V` for an increasing convex `g`: there is a direct
and extremal `f ∈ E` that solves Nature's problem (N*).

**Formalization Note** (N*) is stated for the prior `µ₀ ∈ [0,1]`, the principal payoff `v` (standing
assumptions) and `U_φ = g ∘ v`. The premise that the weak-optimism path is nondecreasing and
right-continuous is the corrected hypothesis of Theorem 4 (i): when `µ*_{U_φ}` jumps below the prior
at `l*_{U_φ}(µ₀)`, [OC-S] (`µ ≤ µ*_{U_φ}(l)` on the support) already excludes stopping with the prior
belief at the agent's static optimum. -/
theorem lemma_10 (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by sorry

end RobustTechReg
