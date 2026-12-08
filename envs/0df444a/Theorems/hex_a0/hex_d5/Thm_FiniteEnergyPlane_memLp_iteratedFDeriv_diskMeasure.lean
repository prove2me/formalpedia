-- Prove2me | Theorems.hex_a0.hex_d5.Thm_FiniteEnergyPlane_memLp_iteratedFDeriv_diskMeasure
-- name    : FiniteEnergyPlane.memLp_iteratedFDeriv_diskMeasure
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:58:53.486838+00:00
-- url     : https://prove2.me/theorems/a0d5c6fc-625c-551c-a696-e722c983ab46
-- title:
--   Iterated derivatives of maps smooth on the closed disk are L^4 on the open disk
-- statement:
--   Let $X$ be a real normed space and let $f:\mathbb C\to X$ be smooth on the closed unit disk $\overline{\mathbb D}$ (in the sense of `ContDiffOn ℝ ∞` on $\overline{\mathbb D}$). Then for every $j\ge 0$ the $j$-th iterated Fréchet derivative $D^j f$ belongs to $L^4(\mathbb D)$, where $\mathbb D$ is the open unit disk with Lebesgue measure.
--
--   Role: the basic integrability fact behind the $L^4$ jet spaces `diskJet2`/`diskJet1` of the definition module `FiniteEnergyPlane_DiskSobolevJets` (Hofer's local disk family, Thm 17).
--
--   Formalization note: `diskMeasure` is `volume.restrict (ball 0 1)` and the derivative is the global `iteratedFDeriv`.
-- source:
--   Standard; cf. H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Every iterated derivative of a map smooth on the closed unit disk is in `L⁴` of the open
unit disk. -/
theorem memLp_iteratedFDeriv_diskMeasure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : ℕ) (f : ℂ → X) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    MemLp (iteratedFDeriv ℝ j f) 4 diskMeasure := by
  sorry

end FiniteEnergyPlane
