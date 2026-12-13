-- Prove2me | Theorems.hex_88.hex_c0.Thm_ElliottHalberstam_sum_inv_totient_le_sq
-- name    : ElliottHalberstam.sum_inv_totient_le_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:32:46.15176+00:00
-- url     : https://prove2.me/theorems/88c01a98-ba41-5ad9-93ce-415ec07785b8
-- title:
--   Σ_{k ≤ Q} 1/φ(k) ≤ 8 (log x)² for natural Q ≤ x, x > 2
-- statement:
--   If $x > 2$ and $Q$ is a natural number with $Q \le x$, then
--   $$\sum_{k=1}^{Q} \frac{1}{\varphi(k)} \le 8 (\log x)^2 .$$
--
--   _Role:_ a convenient form of the bound for $\sum 1/\varphi(k)$ in the final assembly.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Asymptotics.lean#L60-L78

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_inv_totient_le_sq {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ ≤ 8 * Real.log x ^ 2 := by sorry
