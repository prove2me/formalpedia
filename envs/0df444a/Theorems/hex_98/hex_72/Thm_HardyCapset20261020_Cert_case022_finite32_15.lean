-- Prove2me | Theorems.hex_98.hex_72.Thm_HardyCapset20261020_Cert_case022_finite32_15
-- name    : HardyCapset20261020.Cert.case022_finite32_15
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:02:59.636264+00:00
-- url     : https://prove2.me/theorems/9872db61-4298-4671-b069-e6272df83986
-- title:
--   Finite row and cover checks for orbit 022, block 16
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [480, 512) for the original orbit 022 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_1c.hex_65.Def_HardyCapsetCertificate02220261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case022_finite32_15 (j : Fin 32) :
    ((if 480+j.val < certificate022.rows.size then rowB certificate022 certificate022.rows[480+j.val]! else true) &&
    (if 480+j.val < certificate022.pool.size then localCoverB certificate022 (480+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
