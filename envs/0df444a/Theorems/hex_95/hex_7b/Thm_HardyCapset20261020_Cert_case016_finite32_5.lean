-- Prove2me | Theorems.hex_95.hex_7b.Thm_HardyCapset20261020_Cert_case016_finite32_5
-- name    : HardyCapset20261020.Cert.case016_finite32_5
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:50:36.860272+00:00
-- url     : https://prove2.me/theorems/957b7932-5a17-465f-bcb1-b7684b802541
-- title:
--   Finite row and cover checks for orbit 016, block 6
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [160, 192) for the original orbit 016 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_5d.hex_39.Def_HardyCapsetCertificate01620261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case016_finite32_5 (j : Fin 32) :
    ((if 160+j.val < certificate016.rows.size then rowB certificate016 certificate016.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate016.pool.size then localCoverB certificate016 (160+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
