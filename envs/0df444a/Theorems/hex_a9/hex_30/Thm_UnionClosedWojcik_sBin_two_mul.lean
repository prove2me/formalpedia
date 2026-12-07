-- Prove2me | Theorems.hex_a9.hex_30.Thm_UnionClosedWojcik_sBin_two_mul
-- name    : UnionClosedWojcik.sBin_two_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:06:46.238652+00:00
-- url     : https://prove2.me/theorems/a9301d5d-0e39-5d2c-9634-d6ad5aadabd9
-- title:
--   Even-Step Recurrence for $S_{\mathrm{bin}}$ ($S_{\mathrm{bin}}(2m) = 2 S_{\mathrm{bin}}(m) + m$)
-- statement:
--   For every $m \in \mathbb{N}$:
--
--   $$S_{\mathrm{bin}}(2m) \;=\; 2\,S_{\mathrm{bin}}(m) + m.$$
--
--   This recurrence splits the sum into even and odd indices and drives the inductive proof of Hart's (1976) binary-sum inequality.
--
--   **Formalization Note** Constructive induction on $m$ (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L92-L99

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.sBin_two_mul (m : Nat) : sBin (2 * m) = 2 * sBin m + m := by sorry
