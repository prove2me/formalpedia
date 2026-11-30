-- Prove2me | Theorems.hex_4a.hex_42.Thm_HardyCapset20261020_Cert_case029_finite32_6
-- name    : HardyCapset20261020.Cert.case029_finite32_6
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:33:40.607037+00:00
-- url     : https://prove2.me/theorems/4a4238de-4d88-401b-a228-8e9cf69b32f8
-- title:
--   Finite row and cover checks for orbit 029, block 7
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [192, 224) for the original orbit 029 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_bc.hex_1f.Def_HardyCapsetCertificate02920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case029_finite32_6 (j : Fin 32) :
    ((if 192+j.val < certificate029.rows.size then rowB certificate029 certificate029.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate029.pool.size then localCoverB certificate029 (192+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
