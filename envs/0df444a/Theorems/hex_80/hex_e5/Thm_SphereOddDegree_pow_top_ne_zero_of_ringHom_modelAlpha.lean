-- Prove2me | Theorems.hex_80.hex_e5.Thm_SphereOddDegree_pow_top_ne_zero_of_ringHom_modelAlpha
-- name    : SphereOddDegree.pow_top_ne_zero_of_ringHom_modelAlpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:28:26.781052+00:00
-- url     : https://prove2.me/theorems/80e5cf25-16fc-566e-9388-8df9a9c0d975
-- title:
--   Sphere Odd Degree: pow top ne zero of ring Hom model Alpha
-- statement:
--   **Conditional top-power nonvanishing** — the conditional `αⁿ ≠ 0`. If a ring
--   homomorphism carries `a` to `modelAlpha n`, then `aⁿ ≠ 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L98-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L98-L101

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.pow_top_ne_zero_of_ringHom_modelAlpha {R : Type*} [CommRing R] {n : ℕ}
    (Φ : R →+* RPnCohomologyRingModel n) {a : R} (ha : Φ a = modelAlpha n) :
    a ^ n ≠ 0 := by sorry
