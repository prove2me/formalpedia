-- Prove2me | Theorems.hex_9f.hex_ab.Thm_RobustTechReg_lemma_11
-- name    : RobustTechReg.lemma_11
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:37.516917+00:00
-- url     : https://prove2.me/theorems/9fab833c-a842-5dd0-b638-1740ffee38f2
-- title:
--   Lemma 11 (Worst-case is obedient bad news) — (N*) has an obedient bad news solution (corrected: admissible weak-optimism path)
-- statement:
--   **Lemma 11 (Worst-case is obedient bad news).** If $U_\varphi=g\circ V$ for an increasing convex $g$, there exists an obedient bad news process $f$ that solves (N*) — provided the weak-optimism path for $U_\varphi$ is nondecreasing and right-continuous.
--
--   Differences from the source:
--   - reading: "increasing convex g" → strictly increasing convex g; reason: as in Assumption 1 (see RobustTechReg.Setting)
--   - reading: µ*_{U_φ}(L) → the convention µ*_{U_φ}(L) = 1 (p. 75); reason: used for [OC-S] at the top level, where the extremal distributions put belief 1
--   - correction: Lemma stated in the proof of Theorem 4 (i) without further hypotheses → premise: the weak-optimism path of Definition 4 for U_φ = g ∘ V is nondecreasing and right-continuous; reason: the corrected hypothesis of Theorem 4 (i); when µ*_{U_φ}(l*_{U_φ}(µ₀)) < µ₀ (e.g. a discrete L with µ₀ strictly inside a step of l*_{U_φ}), [OC-S] excludes stopping with the prior at the agent's static optimum and the reduction of Step 1 breaks down. Excluded: those cases
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 11, p. 74

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 11 (Worst-case is obedient bad news)** (arXiv:2408.17398v2, Lemma 11, p. 74; corrected:
admissible weak-optimism path). If `U_φ = g ∘ V` for an increasing convex `g`, then there exists an
obedient bad news process `f` that solves (N*).

**Formalization Note** Same setting and premise as Lemma 10 (`lemma_10`). -/
theorem lemma_11 (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l) :
    ∃ f : Measure (ℝ × ℝ), IsObedientBadNews L f ∧ SolvesNStar L μ₀ v (v.comp g) f := by sorry

end RobustTechReg
