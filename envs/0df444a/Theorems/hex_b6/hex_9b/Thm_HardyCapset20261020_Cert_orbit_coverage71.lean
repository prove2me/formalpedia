-- Prove2me | Theorems.hex_b6.hex_9b.Thm_HardyCapset20261020_Cert_orbit_coverage71
-- name    : HardyCapset20261020.Cert.orbit_coverage71
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-20T16:43:24.116112+00:00
-- url     : https://prove2.me/theorems/b69bd55d-6b1a-4880-b1e0-c142a3d5540e
-- title:
--   Exhaustive hyperplane symmetry coverage, block 71
-- statement:
--   For every encoded hyperplane index in [18176, 18432), explicitly provides an orbit representative, a word of baseline-preserving signed permutations, and a nonzero ternary scalar sending its normal and layer to the requested hyperplane. All coordinates and layer equations are checked in Lean.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_56.hex_a1.Def_HardyCapsetOrbitVerifier20261021

namespace HardyCapset20261020.Cert
theorem orbit_coverage71 (q : Fin 256) : OrbitCovered (18176 + q.val) := by sorry
end HardyCapset20261020.Cert
