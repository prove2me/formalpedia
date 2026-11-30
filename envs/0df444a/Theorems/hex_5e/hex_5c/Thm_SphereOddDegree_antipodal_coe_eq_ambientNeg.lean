-- Prove2me | Theorems.hex_5e.hex_5c.Thm_SphereOddDegree_antipodal_coe_eq_ambientNeg
-- name    : SphereOddDegree.antipodal_coe_eq_ambientNeg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:10.033129+00:00
-- url     : https://prove2.me/theorems/5e5cfef7-e080-59b9-a0a8-b7d8b5760417
-- title:
--   Sphere Odd Degree: antipodal coe eq ambient Neg
-- statement:
--   **Compatibility with ambient negation.** The bundled antipodal self-map
--   `antipodal n` is the restriction to the unit sphere of the ambient linear map
--   `-LinearMap.id`: on underlying vectors, `↑(antipodal n x) = (-LinearMap.id) ↑x`.
--   This is the precise sense in which the orientation sign `det_ambientNeg = (-1)^(n+1)`
--   governs the antipodal map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L49-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L49-L52

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.antipodal_coe_eq_ambientNeg {n : ℕ} (x : Sphere n) :
    ((antipodal n x : Sphere n) : EuclideanSpace ℝ (Fin (n + 1)))
      = ambientNeg n (x : EuclideanSpace ℝ (Fin (n + 1))) := by sorry
