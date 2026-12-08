-- Prove2me | Theorems.hex_6e.hex_83.Thm_FiniteEnergyPlane_norm_diskJet2_sobolevNorm
-- name    : FiniteEnergyPlane.norm_diskJet2_sobolevNorm
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:59:23.482793+00:00
-- url     : https://prove2.me/theorems/6e83931f-4eb8-5eb3-8cc0-acdd95a90296
-- title:
--   The L^4 2-jet norm is comparable to the W^{2,4} norm on the disk
-- statement:
--   For $f:\mathbb C\to V_1=\mathbb R^4$ smooth on the closed unit disk,
--   $$\|\mathrm{jet}_2 f\|\le \|f\|_{W^{2,4}(\mathbb D)}\le 3\,\|\mathrm{jet}_2 f\|,$$
--   where $\|\mathrm{jet}_2 f\|$ is the (max) product norm of $(f,Df,D^2f)$ in $L^4(\mathbb D)^3$ (`diskJet2`) and $\|f\|_{W^{2,4}(\mathbb D)}=\sum_{j\le 2}\|D^jf\|_{L^4(\mathbb D)}$ (`DbarRegularity.sobolevNorm 2 4`).
--
--   Role: translates estimates in the Sobolev norm `sobolevNorm` into the norm of the jet space `diskW2p` and back (Hofer's local disk family, Thm 17).
--
--   Formalization note: the comparison is stated in `ℝ≥0∞`, with `ENNReal.ofReal` applied to the real jet norm.
-- source:
--   Standard; cf. H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The norm of the `L⁴` 2-jet and the `W^{2,4}` norm of a map smooth on the closed unit disk are
comparable. -/
theorem norm_diskJet2_sobolevNorm (f : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ENNReal.ofReal ‖diskJet2 f‖ ≤ DbarRegularity.sobolevNorm 2 4 (ball 0 1) f ∧
      DbarRegularity.sobolevNorm 2 4 (ball 0 1) f ≤ 3 * ENNReal.ofReal ‖diskJet2 f‖ := by
  sorry

end FiniteEnergyPlane
