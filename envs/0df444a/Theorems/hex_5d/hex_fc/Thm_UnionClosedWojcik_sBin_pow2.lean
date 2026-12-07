-- Prove2me | Theorems.hex_5d.hex_fc.Thm_UnionClosedWojcik_sBin_pow2
-- name    : UnionClosedWojcik.sBin_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:06:35.91109+00:00
-- url     : https://prove2.me/theorems/5dfc9cb3-33fb-56ab-b2da-2bf4f31a183e
-- title:
--   Exact Power-of-Two Binary Weight Formula ($2 S_{\mathrm{bin}}(2^t) = t \cdot 2^t$)
-- statement:
--   For every $t \in \mathbb{N}$, the total number of ones across the binary expansions of $0, 1, \dots, 2^t - 1$ satisfies:
--
--   $$2\,S_{\mathrm{bin}}(2^t) \;=\; t \cdot 2^t.$$
--
--   **Formalization Note** Tracked reduction importing `sBin_add_pow2` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L82-L90

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.sBin_pow2 (t : Nat) : 2 * sBin (2 ^ t) = t * 2 ^ t := by sorry
