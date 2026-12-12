-- Prove2me | Theorems.hex_8a.hex_7a.Thm_AbelianRamsey_complementary_F_sum
-- name    : AbelianRamsey.complementary_F_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:19:31.482594+00:00
-- url     : https://prove2.me/theorems/8a7ac34c-e0dc-5b5f-af13-939c2b4714dc
-- title:
--   Complementary F sum: **Theorem 6.3 (Complementary Pair Sum):**
-- statement:
--   **Theorem 6.3 (Complementary Pair Sum):**
--       `F(t) + F(p - t) = 2 * p` for `F(t) = t + (t * d) % p` and prime `p ≥ 5`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.complementary_F_sum` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L1115-L1145

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.complementary_F_sum (p d t : Nat) (hp : HasModInv p)
    (hd1 : 1 ≤ d) (hdp : d < p) (ht1 : 1 ≤ t) (htp : t < p) :
    (t + (t * d) % p) + ((p - t) + ((p - t) * d) % p) = 2 * p := by sorry
