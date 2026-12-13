-- Prove2me | Theorems.hex_b3.hex_cd.Thm_ElliottHalberstam_natLog_le
-- name    : ElliottHalberstam.natLog_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:30:52.866951+00:00
-- url     : https://prove2.me/theorems/b3cd1ae0-c71a-5abc-9f1e-41e90acdeb2f
-- title:
--   ⌊log₂ X⌋ ≤ 2 log x for natural X ≤ x, x ≥ 1
-- statement:
--   If $x \ge 1$ is real and $X$ is a natural number with $X \le x$, then
--   $$\lfloor \log_2 X \rfloor \le 2 \log x .$$
--
--   _Role:_ converts binary logarithms into natural logarithms in the prime-power estimates.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L115-L127

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.natLog_le {X : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hx : (X : ℝ) ≤ x) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log x := by sorry
