-- Prove2me | Theorems.hex_ad.hex_84.Thm_SublinearPauli_Fidelity_born_law
-- name    : SublinearPauli.Fidelity.born_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:53.609138+00:00
-- url     : https://prove2.me/theorems/ad845669-0fc4-55b8-b1d3-574de66d856b
-- title:
--   Pauli basis measurement outcomes form a probability distribution
-- statement:
--   Let $\sigma$ be an $N$-qubit density matrix (positive semidefinite, trace one) and $B\in\{X,Y,Z\}^N$ a Pauli basis with effects $M_x^B=\bigotimes_{j}\frac{I+x_jB_j}{2}$, $x\in\{-1,1\}^N$. Then
--
--   1. $\operatorname{Re}\operatorname{Tr}(\sigma M_x^B)\ge 0$ for every $x$, and
--   2. $\sum_{x\in\{-1,1\}^N}\operatorname{Re}\operatorname{Tr}(\sigma M_x^B)=1$.
--
--   These are the POVM constraints $M_x^B\succeq 0$, $\sum_x M_x^B=I$ applied through Born's rule, so the outcome law of one copy measured in basis $B$ is a probability distribution.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, §4.2, pp.8–9 (POVM constraints and Born's rule)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- The Born law of a Pauli basis measurement of a density matrix is a probability distribution
(§4.2, p.8–9): `Tr[σ M_x^B] ≥ 0` and `Σ_x Tr[σ M_x^B] = 1`. -/
theorem born_law {N : ℕ} (σ : Op N) (hσ : WildeQIT.IsDensityOperator σ) (B : PauliBasis N) :
    (∀ x : PSDPolyApprox.Cube N, 0 ≤ bornProb σ B x) ∧
      ∑ x : PSDPolyApprox.Cube N, bornProb σ B x = 1 := by sorry

end SublinearPauli.Fidelity
