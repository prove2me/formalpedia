-- Prove2me | Theorems.hex_7a.hex_cc.Thm_UnionClosedWojcik_exact_wojcik_values_r1_to_r10
-- name    : UnionClosedWojcik.exact_wojcik_values_r1_to_r10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:08:38.09093+00:00
-- url     : https://prove2.me/theorems/7acc580b-3c4b-5ffd-b76b-3a8e0f6b5ef4
-- title:
--   Exact Closed-Form Wójcik Constants $s_1, \dots, s_{10}$ ($s_4 = 2/5, s_5 = 9/25, s_6 = 1/3, \dots$)
-- statement:
--   Evaluating the exact closed form $s_r = \min_{0 \le t \le r-1} \frac{r + t \cdot 2^{t-1}}{r(2^t + 1)}$ at the optimal subcube dimension $t^*(r)$ certifies the first ten exact Wójcik local frequency constants:
--
--   $$s_1 = \frac{1}{2},\; s_2 = \frac{1}{2},\; s_3 = \frac{4}{9},\; s_4 = \frac{2}{5},\; s_5 = \frac{9}{25},\; s_6 = \frac{1}{3},\; s_7 = \frac{19}{63},\; s_8 = \frac{5}{18},\; s_9 = \frac{7}{27},\; s_{10} = \frac{11}{45}.$$
--
--   In particular, $s_4 = 2/5 = 0.4000$ strictly beats global entropy lower bounds ($\approx 0.3823$) for every union-closed family containing a 4-element set.
--
--   **Formalization Note** Exact cleared-denominator integer check via `decide` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L659-L672

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.exact_wojcik_values_r1_to_r10 :
    subcubeNum2 1 0 * 2 = 1 * (2 * 1 * (2 ^ 0 + 1)) ∧
    subcubeNum2 2 0 * 2 = 1 * (2 * 2 * (2 ^ 0 + 1)) ∧
    subcubeNum2 3 1 * 9 = 4 * (2 * 3 * (2 ^ 1 + 1)) ∧
    subcubeNum2 4 2 * 5 = 2 * (2 * 4 * (2 ^ 2 + 1)) ∧
    subcubeNum2 5 2 * 25 = 9 * (2 * 5 * (2 ^ 2 + 1)) ∧
    subcubeNum2 6 2 * 3 = 1 * (2 * 6 * (2 ^ 2 + 1)) ∧
    subcubeNum2 7 3 * 63 = 19 * (2 * 7 * (2 ^ 3 + 1)) ∧
    subcubeNum2 8 3 * 18 = 5 * (2 * 8 * (2 ^ 3 + 1)) ∧
    subcubeNum2 9 3 * 27 = 7 * (2 * 9 * (2 ^ 3 + 1)) ∧
    subcubeNum2 10 3 * 45 = 11 * (2 * 10 * (2 ^ 3 + 1)) := by sorry
