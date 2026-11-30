-- Prove2me | Theorems.hex_d7.hex_cc.Thm_HardyCapset20261020_Cert_case178_finite32_12
-- name    : HardyCapset20261020.Cert.case178_finite32_12
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T03:20:38.905449+00:00
-- url     : https://prove2.me/theorems/d7cc1336-41a7-4638-912e-262a4a8a610e
-- title:
--   Finite row and cover checks for orbit 178, block 13
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [384, 416) for the original orbit 178 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_6a.hex_70.Def_HardyCapsetCertificate17820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case178_finite32_12 (j : Fin 32) :
    ((if 384+j.val < certificate178.rows.size then rowB certificate178 certificate178.rows[384+j.val]! else true) &&
    (if 384+j.val < certificate178.pool.size then localCoverB certificate178 (384+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
