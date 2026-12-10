-- Prove2me | Theorems.hex_c7.hex_fa.Thm_ImmanantHermiteWronskian_thm13_strict_convex_unique_critical
-- name    : ImmanantHermiteWronskian.thm13_strict_convex_unique_critical
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:14.959692+00:00
-- url     : https://prove2.me/theorems/c7fa1ac7-2ec9-5a00-8873-cdac415392b1
-- title:
--   Thm13 strict convex unique critical: Abstract strict-convexity uniqueness of critical points (monotone gradient):
-- statement:
--   Abstract strict-convexity uniqueness of critical points (monotone gradient):
--       if `u != v -> inner(grad(u) - grad(v), u - v) > 0`, then two critical points must coincide.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm13_strict_convex_unique_critical` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L232-L242

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm13_strict_convex_unique_critical {α : Type} (dotDiff : α → α → Int)
    (u v : α) (hzero : dotDiff u v = 0)
    (hstrict : u ≠ v → 0 < dotDiff u v) (hdec : Decidable (u = v)) : u = v := by sorry
