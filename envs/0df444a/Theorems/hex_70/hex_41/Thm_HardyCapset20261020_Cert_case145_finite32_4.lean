-- Prove2me | Theorems.hex_70.hex_41.Thm_HardyCapset20261020_Cert_case145_finite32_4
-- name    : HardyCapset20261020.Cert.case145_finite32_4
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:56:25.450143+00:00
-- url     : https://prove2.me/theorems/704185d5-09eb-4cbf-b2fe-8d7aa3b079c9
-- title:
--   Finite row and cover checks for orbit 145, block 5
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [128, 160) for the original orbit 145 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f6.hex_b6.Def_HardyCapsetCertificate14520261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case145_finite32_4 (j : Fin 32) :
    ((if 128+j.val < certificate145.rows.size then rowB certificate145 certificate145.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate145.pool.size then localCoverB certificate145 (128+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
