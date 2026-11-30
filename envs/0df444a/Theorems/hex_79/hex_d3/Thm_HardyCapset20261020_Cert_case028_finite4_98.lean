-- Prove2me | Theorems.hex_79.hex_d3.Thm_HardyCapset20261020_Cert_case028_finite4_98
-- name    : HardyCapset20261020.Cert.case028_finite4_98
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:27:55.105926+00:00
-- url     : https://prove2.me/theorems/79d32454-86c8-4245-bf59-f7c5eb738a72
-- title:
--   Finite row and cover checks for orbit 028, block 99
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [392, 396) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_98 (j : Fin 4) :
    ((if 392+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[392+j.val]! else true) &&
    (if 392+j.val < certificate028.pool.size then localCoverB certificate028 (392+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
