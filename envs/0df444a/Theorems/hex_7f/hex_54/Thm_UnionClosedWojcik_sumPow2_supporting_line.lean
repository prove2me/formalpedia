-- Prove2me | Theorems.hex_7f.hex_54.Thm_UnionClosedWojcik_sumPow2_supporting_line
-- name    : UnionClosedWojcik.sumPow2_supporting_line
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:07:21.966708+00:00
-- url     : https://prove2.me/theorems/7f542f6a-fbae-531c-9c64-6edd61df79e4
-- title:
--   List-Summed Discrete Supporting Line for Power-of-Two Weights
-- statement:
--   For every $q \in \mathbb{N}$ and finite list `ds : List Nat`:
--
--   $$2^q \cdot \bigl(\mathrm{sumExp}(ds) + |ds|\bigr) \;\le\; \mathrm{sumPow2}(ds) + q \cdot |ds| \cdot 2^q.$$
--
--   **Formalization Note** Tracked reduction importing `pow2_supporting_line` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L205-L219

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.sumPow2_supporting_line (q : Nat) (ds : List Nat) :
    ds.length * 2 ^ q + sumExp ds * 2 ^ q ≤ sumPow2 ds + (ds.length * q) * 2 ^ q := by sorry
