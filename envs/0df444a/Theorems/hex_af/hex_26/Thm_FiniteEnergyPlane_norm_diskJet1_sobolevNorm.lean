-- Prove2me | Theorems.hex_af.hex_26.Thm_FiniteEnergyPlane_norm_diskJet1_sobolevNorm
-- name    : FiniteEnergyPlane.norm_diskJet1_sobolevNorm
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:59:28.654864+00:00
-- url     : https://prove2.me/theorems/af26669a-ada9-518a-8c63-ec2f4b6ea1c3
-- title:
--   The L^4 1-jet norm is comparable to the W^{1,4} norm on the disk
-- statement:
--   For $f:\mathbb C\to V_1=\mathbb R^4$ smooth on the closed unit disk,
--   $$\|\mathrm{jet}_1 f\|\le \|f\|_{W^{1,4}(\mathbb D)}\le 2\,\|\mathrm{jet}_1 f\|,$$
--   where $\|\mathrm{jet}_1 f\|$ is the (max) product norm of $(f,Df)$ in $L^4(\mathbb D)^2$ (`diskJet1`) and $\|f\|_{W^{1,4}(\mathbb D)}=\|f\|_{L^4}+\|Df\|_{L^4}$ (`DbarRegularity.sobolevNorm 1 4`).
--
--   Role: translates estimates in the Sobolev norm `sobolevNorm` into the norm of the jet space `diskW1p` and back (Hofer's local disk family, Thm 17).
--
--   Formalization note: the comparison is stated in `ℝ≥0∞`, with `ENNReal.ofReal` applied to the real jet norm.
-- source:
--   Standard; cf. H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The norm of the `L⁴` 1-jet and the `W^{1,4}` norm of a map smooth on the closed unit disk are
comparable. -/
theorem norm_diskJet1_sobolevNorm (f : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ENNReal.ofReal ‖diskJet1 f‖ ≤ DbarRegularity.sobolevNorm 1 4 (ball 0 1) f ∧
      DbarRegularity.sobolevNorm 1 4 (ball 0 1) f ≤ 2 * ENNReal.ofReal ‖diskJet1 f‖ := by
  sorry

end FiniteEnergyPlane
