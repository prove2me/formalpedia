-- Prove2me | Theorems.hex_d5.hex_54.Thm_ElliottHalberstam_sum_abs_EPsi_sub_ETheta_le
-- name    : ElliottHalberstam.sum_abs_EPsi_sub_ETheta_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:31:38.908967+00:00
-- url     : https://prove2.me/theorems/d55479bf-7afc-5360-af8d-7b01fbfcf4dc
-- title:
--   Averaged comparison of the ψ and ϑ error terms
-- statement:
--   For $x \ge 1$, $Q \in \mathbb{N}$ and $T > 0$, with $\ell = 2 + \log x$,
--   $$\sum_{q=1}^{Q} |E_\psi(x;q) - E_\vartheta(x;q)| \le 2\ell^2\Big(Q(T+1) + \frac{8x\ell^2}{T}\Big) + 2\sqrt x\,\log x\,\big(\lfloor\log_2 Q\rfloor + 1\big)(1 + \log Q).$$
--
--   _Role:_ the explicit inequality behind the equivalence of the $\psi$ and $\vartheta$ forms of $EH(\theta)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L286-L314

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_abs_EPsi_sub_ETheta_le {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q| ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := by sorry
