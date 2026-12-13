-- Prove2me | Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le
-- name    : ElliottHalberstam.natLog_add_one_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:32:35.533502+00:00
-- url     : https://prove2.me/theorems/9c337699-b3c8-56de-a5d1-f9038de5578d
-- title:
--   ⌊log₂ M⌋ + 1 ≤ 3 log x for natural M ≤ x, x > 2
-- statement:
--   If $x > 2$ and $M$ is a natural number with $M \le x$, then
--   $$\lfloor \log_2 M \rfloor + 1 \le 3 \log x .$$
--
--   _Role:_ bounds the number of dyadic blocks by a multiple of $\log x$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Asymptotics.lean#L45-L58

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.natLog_add_one_le {x : ℝ} (hx : 2 < x) {M : ℕ} (hM : (M : ℝ) ≤ x) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by sorry
