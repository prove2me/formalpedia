-- Prove2me | Theorems.hex_52.hex_9f.Thm_HardyCapset20261020_Cert_case017_finite32_3
-- name    : HardyCapset20261020.Cert.case017_finite32_3
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:55:23.169661+00:00
-- url     : https://prove2.me/theorems/529fa3ec-6e5e-4d4f-a758-b3d77b5f23b4
-- title:
--   Finite row and cover checks for orbit 017, block 4
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [96, 128) for the original orbit 017 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case017_finite32_3 (j : Fin 32) :
    ((if 96+j.val < certificate017.rows.size then rowB certificate017 certificate017.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate017.pool.size then localCoverB certificate017 (96+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
