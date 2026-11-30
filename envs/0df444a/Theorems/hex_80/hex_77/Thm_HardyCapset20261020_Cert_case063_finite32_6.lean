-- Prove2me | Theorems.hex_80.hex_77.Thm_HardyCapset20261020_Cert_case063_finite32_6
-- name    : HardyCapset20261020.Cert.case063_finite32_6
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:41:58.930729+00:00
-- url     : https://prove2.me/theorems/8077147c-3f9f-4c89-a7f6-98b251ca2800
-- title:
--   Finite row and cover checks for orbit 063, block 7
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [192, 224) for the original orbit 063 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_df.hex_34.Def_HardyCapsetCertificate06320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case063_finite32_6 (j : Fin 32) :
    ((if 192+j.val < certificate063.rows.size then rowB certificate063 certificate063.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate063.pool.size then localCoverB certificate063 (192+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
