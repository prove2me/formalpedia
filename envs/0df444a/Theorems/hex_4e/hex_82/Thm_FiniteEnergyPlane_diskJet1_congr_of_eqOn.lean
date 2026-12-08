-- Prove2me | Theorems.hex_4e.hex_82.Thm_FiniteEnergyPlane_diskJet1_congr_of_eqOn
-- name    : FiniteEnergyPlane.diskJet1_congr_of_eqOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:59:29.5109+00:00
-- url     : https://prove2.me/theorems/4e829ebf-93dc-564a-b776-0735bfd2b9db
-- title:
--   The L^4 1-jet only depends on the values on the open disk
-- statement:
--   If two maps $f,g:\mathbb C\to V_1=\mathbb R^4$ agree on the open unit disk $\mathbb D$, then their $L^4$ 1-jets coincide: $\mathrm{jet}_1 f=\mathrm{jet}_1 g$ (`diskJet1`). No regularity is assumed.
--
--   Role: lets an operator given pointwise on the open disk (such as a linearized Cauchy–Riemann operator) be replaced by any representative that agrees with it there (Hofer's local disk family, Thm 17).
-- source:
--   Standard; cf. H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 1-jet only depends on the values on the open unit disk. -/
theorem diskJet1_congr_of_eqOn (f g : ℂ → V 1) (h : Set.EqOn f g (ball 0 1)) :
    diskJet1 f = diskJet1 g := by
  sorry

end FiniteEnergyPlane
