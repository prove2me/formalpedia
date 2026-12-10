-- Prove2me | Theorems.hex_7a.hex_32.Thm_LgtRecoverabilityWilsonV2_creutz_ratio_zero_in_perimeter_law
-- name    : LgtRecoverabilityWilsonV2.creutz_ratio_zero_in_perimeter_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:56:37.4104+00:00
-- url     : https://prove2.me/theorems/7a3249e2-a3a9-576b-ad20-6a463d55db8c
-- title:
--   Creutz ratio zero in perimeter law: T7: Exact Vanishing of Creutz Ratio under Pure Perimeter Law (sigma = 0)
-- statement:
--   T7: Exact Vanishing of Creutz Ratio under Pure Perimeter Law (sigma = 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.creutz_ratio_zero_in_perimeter_law` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L110-L114

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.creutz_ratio_zero_in_perimeter_law (c0 mu R T : Int) :
    negLogWilson c0 mu 0 R T + negLogWilson c0 mu 0 (R - 1) (T - 1)
    - negLogWilson c0 mu 0 R (T - 1) - negLogWilson c0 mu 0 (R - 1) T = 0 := by sorry
