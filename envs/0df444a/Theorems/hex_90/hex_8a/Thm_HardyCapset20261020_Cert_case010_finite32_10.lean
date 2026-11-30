-- Prove2me | Theorems.hex_90.hex_8a.Thm_HardyCapset20261020_Cert_case010_finite32_10
-- name    : HardyCapset20261020.Cert.case010_finite32_10
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:04:19.75339+00:00
-- url     : https://prove2.me/theorems/908a005b-047a-44cc-b197-d75d06397619
-- title:
--   Finite row and cover checks for orbit 010, block 11
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [320, 352) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite32_10 (j : Fin 32) :
    ((if 320+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[320+j.val]! else true) &&
    (if 320+j.val < certificate010.pool.size then localCoverB certificate010 (320+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
