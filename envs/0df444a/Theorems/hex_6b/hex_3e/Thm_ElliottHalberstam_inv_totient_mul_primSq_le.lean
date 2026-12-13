-- Prove2me | Theorems.hex_6b.hex_3e.Thm_ElliottHalberstam_inv_totient_mul_primSq_le
-- name    : ElliottHalberstam.inv_totient_mul_primSq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:54:42.062297+00:00
-- url     : https://prove2.me/theorems/6b3e1aa6-4d4a-5edd-a3b4-4f57f925132e
-- title:
--   Small moduli via Siegel–Walfisz
-- statement:
--   Let $B, C \in \mathbb R$ and assume the Siegel–Walfisz-type bound: $|\psi(x, \chi)| \le C x/(\log x)^B$ for all $x > 2$, all $1 \le q \le (\log x)^B$ and all non-principal characters $\chi$ mod $q$. Then for $x > 2$ and $2 \le d \le (\log x)^B$,
--   $$\frac{1}{\varphi(d)} \sum_{\chi \bmod d \text{ primitive}} |\psi(x, \chi)|^2 \le \Big(\frac{Cx}{(\log x)^B}\Big)^2.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L400-L424

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.inv_totient_mul_primSq_le {B C : ℝ}
    (hSW : ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiChar x χ‖ ≤ C * x / Real.log x ^ B)
    {x : ℝ} (hx : 2 < x) {d : ℕ} (hd : 2 ≤ d) (hdB : (d : ℝ) ≤ Real.log x ^ B) :
    ((d.totient : ℝ))⁻¹ * primSq x d ≤ (C * x / Real.log x ^ B) ^ 2 := by sorry
