-- Prove2me | Theorems.hex_bf.hex_3d.Thm_HardyCapset20261020_Cert_case173_finite32_21
-- name    : HardyCapset20261020.Cert.case173_finite32_21
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T03:14:58.950608+00:00
-- url     : https://prove2.me/theorems/bf3d87ee-16eb-48d5-9445-374417c11873
-- title:
--   Finite row and cover checks for orbit 173, block 22
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [672, 704) for the original orbit 173 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_06.hex_11.Def_HardyCapsetCertificate17320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case173_finite32_21 (j : Fin 32) :
    ((if 672+j.val < certificate173.rows.size then rowB certificate173 certificate173.rows[672+j.val]! else true) &&
    (if 672+j.val < certificate173.pool.size then localCoverB certificate173 (672+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
