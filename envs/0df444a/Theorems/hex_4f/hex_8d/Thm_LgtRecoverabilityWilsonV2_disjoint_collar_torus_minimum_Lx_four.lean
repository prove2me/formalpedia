-- Prove2me | Theorems.hex_4f.hex_8d.Thm_LgtRecoverabilityWilsonV2_disjoint_collar_torus_minimum_Lx_four
-- name    : LgtRecoverabilityWilsonV2.disjoint_collar_torus_minimum_Lx_four
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:53:32.635801+00:00
-- url     : https://prove2.me/theorems/4f8db0f8-147c-59e4-809c-6102e00e1078
-- title:
--   Disjoint collar torus minimum Lx four: T10: Minimum Torus Circumference for Disjoint Two-Sided Collar Separation:
-- statement:
--   T10: Minimum Torus Circumference for Disjoint Two-Sided Collar Separation:
--       To place two 1-column regions A, C on a periodic ring with >= 1 collar column on BOTH sides,
--       Lx >= 1 + 1 + 1 + 1 = 4 (explaining why Lx = 3 has a direct periodic A-C seam).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.disjoint_collar_torus_minimum_Lx_four` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L134-L140

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.disjoint_collar_torus_minimum_Lx_four (Lx a c b1 b2 : Nat)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hsum : a + b1 + c + b2 ≤ Lx) : 4 ≤ Lx := by sorry
