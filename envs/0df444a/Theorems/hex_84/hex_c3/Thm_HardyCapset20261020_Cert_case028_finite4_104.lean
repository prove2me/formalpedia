-- Prove2me | Theorems.hex_84.hex_c3.Thm_HardyCapset20261020_Cert_case028_finite4_104
-- name    : HardyCapset20261020.Cert.case028_finite4_104
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:28:56.586506+00:00
-- url     : https://prove2.me/theorems/84c32ca9-f3ca-450a-84f0-a946adc9a91c
-- title:
--   Finite row and cover checks for orbit 028, block 105
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [416, 420) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_104 (j : Fin 4) :
    ((if 416+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[416+j.val]! else true) &&
    (if 416+j.val < certificate028.pool.size then localCoverB certificate028 (416+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
