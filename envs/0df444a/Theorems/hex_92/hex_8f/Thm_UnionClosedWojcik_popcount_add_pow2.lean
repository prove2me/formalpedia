-- Prove2me | Theorems.hex_92.hex_8f.Thm_UnionClosedWojcik_popcount_add_pow2
-- name    : UnionClosedWojcik.popcount_add_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:06:17.072802+00:00
-- url     : https://prove2.me/theorems/928fb5ad-7a93-520f-84c4-29bbed44241b
-- title:
--   Dyadic Shift Identity for Binary Popcount ($\mathrm{popcount}(2^t + j) = 1 + \mathrm{popcount}(j)$)
-- statement:
--   For every $t, j \in \mathbb{N}$ with $j < 2^t$, adding $2^t$ sets the $t$-th bit without carrying, so:
--
--   $$\mathrm{popcount}(2^t + j) \;=\; 1 + \mathrm{popcount}(j).$$
--
--   **Formalization Note** Constructive induction on $t$ (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L50-L70

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.popcount_add_pow2 (t j : Nat) (hj : j < 2 ^ t) :
    popcount (2 ^ t + j) = 1 + popcount j := by sorry
