-- Prove2me | Theorems.hex_8e.hex_d3.Thm_UnionClosedWojcik_sBin_two_mul_add_one
-- name    : UnionClosedWojcik.sBin_two_mul_add_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:06:54.476395+00:00
-- url     : https://prove2.me/theorems/8ed3e03c-5d3d-5d5b-a076-a211561cf421
-- title:
--   Odd-Step Recurrence for $S_{\mathrm{bin}}$ ($S_{\mathrm{bin}}(2m + 1) = S_{\mathrm{bin}}(m + 1) + S_{\mathrm{bin}}(m) + m$)
-- statement:
--   For every $m \in \mathbb{N}$:
--
--   $$S_{\mathrm{bin}}(2m + 1) \;=\; S_{\mathrm{bin}}(m + 1) + S_{\mathrm{bin}}(m) + m.$$
--
--   **Formalization Note** Tracked reduction importing `sBin_two_mul` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L101-L104

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.sBin_two_mul_add_one (m : Nat) : sBin (2 * m + 1) = sBin (m + 1) + sBin m + m := by sorry
