-- Prove2me | Theorems.hex_a4.hex_6b.Thm_HardyCapset20261020_Cert_case010_finite16_24
-- name    : HardyCapset20261020.Cert.case010_finite16_24
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:11:13.368523+00:00
-- url     : https://prove2.me/theorems/a46bf2ba-fccf-4c6f-a6c9-12d6c89f98a9
-- title:
--   Finite row and cover checks for orbit 010, block 25
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [384, 400) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite16_24 (j : Fin 16) :
    ((if 384+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[384+j.val]! else true) &&
    (if 384+j.val < certificate010.pool.size then localCoverB certificate010 (384+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
