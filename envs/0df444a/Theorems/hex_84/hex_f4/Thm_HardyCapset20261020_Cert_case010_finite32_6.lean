-- Prove2me | Theorems.hex_84.hex_f4.Thm_HardyCapset20261020_Cert_case010_finite32_6
-- name    : HardyCapset20261020.Cert.case010_finite32_6
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:03:26.25737+00:00
-- url     : https://prove2.me/theorems/84f44bd1-a34e-4de0-abf5-01ce647f65eb
-- title:
--   Finite row and cover checks for orbit 010, block 7
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [192, 224) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite32_6 (j : Fin 32) :
    ((if 192+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate010.pool.size then localCoverB certificate010 (192+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
