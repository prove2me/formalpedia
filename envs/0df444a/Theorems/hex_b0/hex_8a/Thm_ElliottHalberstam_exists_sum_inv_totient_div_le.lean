-- Prove2me | Theorems.hex_b0.hex_8a.Thm_ElliottHalberstam_exists_sum_inv_totient_div_le
-- name    : ElliottHalberstam.exists_sum_inv_totient_div_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:54:07.869072+00:00
-- url     : https://prove2.me/theorems/b08a50ba-8edb-583a-b2d2-3d8ff73cd1a2
-- title:
--   The series Σ 1/(k φ(k)) converges
-- statement:
--   There is a constant $K$ such that for every $Q \in \mathbb N$,
--   $$\sum_{1 \le k \le Q} \frac{1}{k\,\varphi(k)} \le K.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L351-L373

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.exists_sum_inv_totient_div_le :
    ∃ K : ℝ, ∀ Q : ℕ, ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ / k ≤ K := by sorry
