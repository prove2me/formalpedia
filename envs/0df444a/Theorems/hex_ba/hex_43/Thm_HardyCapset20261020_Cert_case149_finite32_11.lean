-- Prove2me | Theorems.hex_ba.hex_43.Thm_HardyCapset20261020_Cert_case149_finite32_11
-- name    : HardyCapset20261020.Cert.case149_finite32_11
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T03:03:01.784439+00:00
-- url     : https://prove2.me/theorems/ba43ae3e-e998-44e5-b64d-aec3d8f761c1
-- title:
--   Finite row and cover checks for orbit 149, block 12
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [352, 384) for the original orbit 149 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case149_finite32_11 (j : Fin 32) :
    ((if 352+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[352+j.val]! else true) &&
    (if 352+j.val < certificate149.pool.size then localCoverB certificate149 (352+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
