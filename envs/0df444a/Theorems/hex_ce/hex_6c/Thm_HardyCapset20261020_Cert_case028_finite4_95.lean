-- Prove2me | Theorems.hex_ce.hex_6c.Thm_HardyCapset20261020_Cert_case028_finite4_95
-- name    : HardyCapset20261020.Cert.case028_finite4_95
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:27:21.549132+00:00
-- url     : https://prove2.me/theorems/ce6c7e7f-ae3c-4a62-af71-c1c3773778c5
-- title:
--   Finite row and cover checks for orbit 028, block 96
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [380, 384) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_95 (j : Fin 4) :
    ((if 380+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[380+j.val]! else true) &&
    (if 380+j.val < certificate028.pool.size then localCoverB certificate028 (380+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
