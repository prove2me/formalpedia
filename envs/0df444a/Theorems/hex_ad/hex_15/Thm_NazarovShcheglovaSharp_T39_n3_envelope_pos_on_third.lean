-- Prove2me | Theorems.hex_ad.hex_15.Thm_NazarovShcheglovaSharp_T39_n3_envelope_pos_on_third
-- name    : NazarovShcheglovaSharp.T39_n3_envelope_pos_on_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:21:16.318113+00:00
-- url     : https://prove2.me/theorems/ad152962-a5bf-59ae-83e0-3cbf643dfdb5
-- title:
--   T39 n3 envelope pos on third: T39: Exact polynomial positivity on [0, 1/3] for n=3:
-- statement:
--   T39: Exact polynomial positivity on [0, 1/3] for n=3:
--       30 D^3 - 34 D^2 x - 45 D x^2 - 15 x^3 >= 0 whenever 0 <= 3x <= D!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T39_n3_envelope_pos_on_third` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L548-L576

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T39_n3_envelope_pos_on_third (x D : Int) (hx : 0 ≤ x) (h3x : 3 * x ≤ D) :
    0 ≤ 30 * (D * D * D) - 34 * (D * D * x) - 45 * (D * x * x) - 15 * (x * x * x) := by sorry
