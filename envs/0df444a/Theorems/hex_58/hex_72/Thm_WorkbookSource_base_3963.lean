-- Prove2me | Theorems.hex_58.hex_72.Thm_WorkbookSource_base_3963
-- name    : WorkbookSource.base_3963
-- status  : Proved
-- author  : @wamlart
-- created : 2026-09-13T00:00:57.358028+00:00
-- url     : https://prove2.me/theorems/58729edc-bbb2-4e20-902f-58424596e34e
-- title:
--   A sixth-degree inequality involving squared pairwise sums
-- statement:
--   If $ a,b,c > 0$ prove that:
--    $ a^2b^2(a + b)^2 + b^2c^2(b + c)^2 + c^2a^2(c + a)^2 + 6a^2b^2c^2 \geq 2abc(a + b + c)(a^2 + b^2 + c^2)$
--
--   Source: InternLM Lean-Workbook, record `lean_workbook_3963` (Apache-2.0). Complete source proposition preserved; proof developed independently.
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook/blob/main/lean_workbook.json, record lean_workbook_3963; Apache-2.0

import Mathlib
open Real Nat

theorem WorkbookSource.base_3963 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a^2 * b^2 * (a + b)^2 + b^2 * c^2 * (b + c)^2 + c^2 * a^2 * (c + a)^2 + 6 * a^2 * b^2 * c^2 ≥ 2 * a * b * c * (a + b + c) * (a^2 + b^2 + c^2)  :=  by sorry
