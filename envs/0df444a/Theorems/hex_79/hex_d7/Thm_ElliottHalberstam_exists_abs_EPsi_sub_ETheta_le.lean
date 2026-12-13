-- Prove2me | Theorems.hex_79.hex_d7.Thm_ElliottHalberstam_exists_abs_EPsi_sub_ETheta_le
-- name    : ElliottHalberstam.exists_abs_EPsi_sub_ETheta_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:31:27.870587+00:00
-- url     : https://prove2.me/theorems/79d777c2-0dc2-5fd9-b9eb-c651445c06fb
-- title:
--   |E_ψ(x; q) − E_ϑ(x; q)| is bounded by one class's prime-power contribution
-- statement:
--   For real $x$ and $q \ge 1$ there is a class $a \in \mathbb{Z}/q\mathbb{Z}$ with
--   $$|E_\psi(x;q) - E_\vartheta(x;q)| \le \big(\psi(x;q,a) - \vartheta(x;q,a)\big) + \frac{\psi(x) - \vartheta(x)}{\varphi(q)},$$
--   where $E_\psi(x;q) = \max_{(a,q)=1}|\psi(x;q,a) - \psi(x)/\varphi(q)|$ and $E_\vartheta$ is the same with $\vartheta$.
--
--   _Role:_ the pointwise comparison of the $\psi$ and $\vartheta$ error terms.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L240-L284

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.exists_abs_EPsi_sub_ETheta_le (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ a : ZMod q, |EPsi x q - ETheta x q| ≤
      (psiMod x q a - thetaMod x q a) +
        (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by sorry
