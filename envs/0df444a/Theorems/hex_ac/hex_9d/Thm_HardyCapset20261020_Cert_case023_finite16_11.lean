-- Prove2me | Theorems.hex_ac.hex_9d.Thm_HardyCapset20261020_Cert_case023_finite16_11
-- name    : HardyCapset20261020.Cert.case023_finite16_11
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T03:24:38.661984+00:00
-- url     : https://prove2.me/theorems/ac9deb33-5cc5-4b61-956a-c7c0ac619263
-- title:
--   Finite row and cover checks for orbit 023, block 12
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [176, 192) for the original orbit 023 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case023_finite16_11 (j : Fin 16) :
    ((if 176+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[176+j.val]! else true) &&
    (if 176+j.val < certificate023.pool.size then localCoverB certificate023 (176+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
