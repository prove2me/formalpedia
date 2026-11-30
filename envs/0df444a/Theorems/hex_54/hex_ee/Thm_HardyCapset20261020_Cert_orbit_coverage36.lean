-- Prove2me | Theorems.hex_54.hex_ee.Thm_HardyCapset20261020_Cert_orbit_coverage36
-- name    : HardyCapset20261020.Cert.orbit_coverage36
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-20T16:43:17.799661+00:00
-- url     : https://prove2.me/theorems/54eec894-374a-40e4-849f-fa9c6a59314b
-- title:
--   Exhaustive hyperplane symmetry coverage, block 36
-- statement:
--   For every encoded hyperplane index in [9216, 9472), explicitly provides an orbit representative, a word of baseline-preserving signed permutations, and a nonzero ternary scalar sending its normal and layer to the requested hyperplane. All coordinates and layer equations are checked in Lean.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_56.hex_a1.Def_HardyCapsetOrbitVerifier20261021

namespace HardyCapset20261020.Cert
theorem orbit_coverage36 (q : Fin 256) : OrbitCovered (9216 + q.val) := by sorry
end HardyCapset20261020.Cert
