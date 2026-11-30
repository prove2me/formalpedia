-- Prove2me | Theorems.hex_af.hex_8c.Thm_HardyCapset20261020_Cert_case011_finite16_20
-- name    : HardyCapset20261020.Cert.case011_finite16_20
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:17:32.788454+00:00
-- url     : https://prove2.me/theorems/af8c0730-2abf-485d-abe2-6a9d3f7e9708
-- title:
--   Finite row and cover checks for orbit 011, block 21
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [320, 336) for the original orbit 011 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case011_finite16_20 (j : Fin 16) :
    ((if 320+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[320+j.val]! else true) &&
    (if 320+j.val < certificate011.pool.size then localCoverB certificate011 (320+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
