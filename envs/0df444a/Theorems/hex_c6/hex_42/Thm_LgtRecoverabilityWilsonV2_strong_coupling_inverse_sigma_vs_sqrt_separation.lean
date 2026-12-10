-- Prove2me | Theorems.hex_c6.hex_42.Thm_LgtRecoverabilityWilsonV2_strong_coupling_inverse_sigma_vs_sqrt_separation
-- name    : LgtRecoverabilityWilsonV2.strong_coupling_inverse_sigma_vs_sqrt_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:54:17.881647+00:00
-- url     : https://prove2.me/theorems/c64251ad-287d-5ea5-9569-c4955480616c
-- title:
--   Strong coupling inverse sigma vs sqrt separation: T13: Strong-coupling separation between sigma^-1 and sigma^-1/2 scaling:
-- statement:
--   T13: Strong-coupling separation between sigma^-1 and sigma^-1/2 scaling:
--       For integer s >= 2 (representing sqrt(sigma) >= 2, i.e., sigma >= 4), s^2 >= 2*s.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.strong_coupling_inverse_sigma_vs_sqrt_separation` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L161-L165

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.strong_coupling_inverse_sigma_vs_sqrt_separation (s : Nat) (hs : 2 ≤ s) :
    2 * s ≤ s * s := by sorry
