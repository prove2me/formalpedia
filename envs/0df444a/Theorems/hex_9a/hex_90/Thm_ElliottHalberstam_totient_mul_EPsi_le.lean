-- Prove2me | Theorems.hex_9a.hex_90.Thm_ElliottHalberstam_totient_mul_EPsi_le
-- name    : ElliottHalberstam.totient_mul_EPsi_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:45:42.692649+00:00
-- url     : https://prove2.me/theorems/9a90b984-83b3-5272-b609-4b43fda944db
-- title:
--   φ(q)E_ψ(x; q) is bounded by character sums
-- statement:
--   For $q \ge 1$ and real $x$,
--   $$\varphi(q)\,E_\psi(x;q) \le |\psi(x,\chi_0) - \psi(x)| + \sum_{\chi \ne \chi_0}|\psi(x,\chi)|,$$
--   where $E_\psi(x;q) = \max_{(a,q)=1}|\psi(x;q,a) - \psi(x)/\varphi(q)|$, $\chi_0$ is the principal character and $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$.
--
--   _Role:_ the first step of the reduction of $E_\psi$ to primitive characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterExpansion.lean#L76-L86

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.totient_mul_EPsi_le {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * EPsi x q ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by sorry
