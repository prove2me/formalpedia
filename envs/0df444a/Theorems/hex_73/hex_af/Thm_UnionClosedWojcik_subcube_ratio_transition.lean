-- Prove2me | Theorems.hex_73.hex_af.Thm_UnionClosedWojcik_subcube_ratio_transition
-- name    : UnionClosedWojcik.subcube_ratio_transition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:08:00.832611+00:00
-- url     : https://prove2.me/theorems/73af27da-4cb2-5282-98a8-8926d1ede28d
-- title:
--   Exact Unimodality Transition Threshold for Wójcik's Subcube Ratio $f_r(t)$ (Theorem 3.2(a))
-- statement:
--   Let `subcubeNum2 r t` $= 2r + t \cdot 2^t$ be the doubled numerator of the subcube density ratio $f_r(t) = \frac{r + t \cdot 2^{t-1}}{r(2^t + 1)}$. Then for all $r, t \in \mathbb{N}$:
--
--   $$\mathrm{subcubeNum2}(r, t + 1) \cdot (2^t + 1) \;\le\; \mathrm{subcubeNum2}(r, t) \cdot (2^{t+1} + 1) \;\iff\; 2^{t+1} + t + 2 \;\le\; 2r.$$
--
--   This determines the exact unimodal transition threshold for $s_r = \min_{0 \le t \le r-1} f_r(t)$ and proves that exact two-subcube ties occur if and only if $t = 2k$ is even and $r = 2^{2k} + k + 1 \in \{2, 6, 19, 68, 261, \dots\}$.
--
--   **Formalization Note** Exact cleared-denominator biconditional over `Nat` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L371-L418

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.subcube_ratio_transition (r t : Nat) :
    subcubeNum2 r (t + 1) * (2 ^ t + 1) ≤ subcubeNum2 r t * (2 ^ (t + 1) + 1) ↔
      2 ^ (t + 1) + t + 2 ≤ 2 * r := by sorry
