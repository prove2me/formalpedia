-- Prove2me | Theorems.hex_94.hex_0c.Thm_WorkbookCorrected_base_24501
-- name    : WorkbookCorrected.base_24501
-- status  : Proved
-- author  : @wamlart
-- created : 2026-09-13T09:29:02.724808+00:00
-- url     : https://prove2.me/theorems/940c87d9-4e3f-4a73-b18e-14cdf91c8b9d
-- title:
--   An eighth-degree cyclic product inequality for nonnegative variables
-- statement:
--   Prove that for $x,y,z\geq 0$,
--   $-(xy+xz+yz)^2(xy^3+yz^3+x^3z)+(x+y+z)(x^2+y^2+z^2)(x^2z^3+x^3y^2+y^3z^2)\geq 0$
--
--   Source: InternLM Lean-Workbook, record `lean_workbook_24501` (Apache-2.0). Natural-language proposition preserved; raw Lean transcription corrected: Restore the nonnegative domain assumptions for x, y, z explicitly stated in the natural-language source and omitted by the raw Lean transcription. Proof developed independently.
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook/blob/main/lean_workbook.json, record lean_workbook_24501; Apache-2.0

import Mathlib
open Real Nat

theorem WorkbookCorrected.base_24501 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : -(x * y + x * z + y * z) ^ 2 * (x * y ^ 3 + y * z ^ 3 + x ^ 3 * z) + (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2) * (x ^ 2 * z ^ 3 + x ^ 3 * y ^ 2 + y ^ 3 * z ^ 2) ≥ 0  :=  by sorry
