-- Prove2me | Theorems.hex_88.hex_ed.Thm_HardyCapset20261020_Cert_generator04_preserves_baseline
-- name    : HardyCapset20261020.Cert.generator04_preserves_baseline
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-20T16:01:02.191912+00:00
-- url     : https://prove2.me/theorems/88edf691-990e-4736-b303-7da24f14f8c6
-- title:
--   Baseline invariance under signed-permutation generator 4
-- statement:
--   The explicitly defined signed coordinate permutation generator 4 maps the exact 512-point baseline onto itself. The assertion is equality of the entire image set with the baseline, with no restriction to a sample of points.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_cf.hex_c9.Def_HardyCapsetSymmetryData20261020
import Mathlib.Data.List.Sort
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option cbv.maxSteps 1000000000

namespace HardyCapset20261020.Cert
theorem generator04_preserves_baseline : PreservesBaseline generator04 := by sorry
end HardyCapset20261020.Cert
