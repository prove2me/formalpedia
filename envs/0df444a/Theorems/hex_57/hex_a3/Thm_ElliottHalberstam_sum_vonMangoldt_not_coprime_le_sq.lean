-- Prove2me | Theorems.hex_57.hex_a3.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le_sq
-- name    : ElliottHalberstam.sum_vonMangoldt_not_coprime_le_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:55:04.573019+00:00
-- url     : https://prove2.me/theorems/57a3c661-657e-54b9-934c-b636fe7c705d
-- title:
--   Prime powers not coprime to q are negligible
-- statement:
--   For real $x > 2$ and $1 \le q \le x$,
--   $$\sum_{0 < n \le x,\ (n, q) > 1} \Lambda(n) \le 3(\log x)^2.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L428-L445

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_vonMangoldt_not_coprime_le_sq {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n ≤ 3 * Real.log x ^ 2 := by sorry
