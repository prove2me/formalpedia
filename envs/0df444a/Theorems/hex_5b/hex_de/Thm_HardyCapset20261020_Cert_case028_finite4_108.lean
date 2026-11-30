-- Prove2me | Theorems.hex_5b.hex_de.Thm_HardyCapset20261020_Cert_case028_finite4_108
-- name    : HardyCapset20261020.Cert.case028_finite4_108
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:29:38.249974+00:00
-- url     : https://prove2.me/theorems/5bde2138-eda7-46cd-9e0f-facf5ab4af20
-- title:
--   Finite row and cover checks for orbit 028, block 109
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [432, 436) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_108 (j : Fin 4) :
    ((if 432+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[432+j.val]! else true) &&
    (if 432+j.val < certificate028.pool.size then localCoverB certificate028 (432+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
