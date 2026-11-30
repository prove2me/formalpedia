-- Prove2me | Theorems.hex_55.hex_a5.Thm_HardyCapset20261020_Cert_case028_finite4_3
-- name    : HardyCapset20261020.Cert.case028_finite4_3
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:10:21.239983+00:00
-- url     : https://prove2.me/theorems/55a55f4a-48f1-4d6e-9a33-46b8bf2fdc89
-- title:
--   Finite row and cover checks for orbit 028, block 4
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [12, 16) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_3 (j : Fin 4) :
    ((if 12+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[12+j.val]! else true) &&
    (if 12+j.val < certificate028.pool.size then localCoverB certificate028 (12+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
