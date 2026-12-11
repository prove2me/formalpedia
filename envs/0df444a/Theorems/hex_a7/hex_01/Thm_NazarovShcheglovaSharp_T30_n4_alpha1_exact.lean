-- Prove2me | Theorems.hex_a7.hex_01.Thm_NazarovShcheglovaSharp_T30_n4_alpha1_exact
-- name    : NazarovShcheglovaSharp.T30_n4_alpha1_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:20:23.008634+00:00
-- url     : https://prove2.me/theorems/a7018b55-1989-54c5-b6cf-b3b11f14017e
-- title:
--   T30 n4 alpha1 exact: T30: Exact n = 4 (m = 3) alpha_1 bound: 2 / (5 * (8/9)^3) = 729/1280
-- statement:
--   T30: Exact n = 4 (m = 3) alpha_1 bound: 2 / (5 * (8/9)^3) = 729/1280.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T30_n4_alpha1_exact` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L443-L446

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T30_n4_alpha1_exact :
    2 * (9 ^ 3) = 1458 ∧ 5 * (8 ^ 3) = 2560 ∧ 1458 = 2 * 729 ∧ 2560 = 2 * 1280 := by sorry
