-- Prove2me | Theorems.hex_da.hex_0d.Thm_BrickworkPorterThomas_Convergence_design_mass_moments
-- name    : BrickworkPorterThomas.Convergence.design_mass_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:10.569715+00:00
-- url     : https://prove2.me/theorems/da0d453b-b932-5874-8118-35160fc0409c
-- title:
--   Approximate designs match the moments of marginal output masses
-- statement:
--   Let $n=2M$, $d=2^n$, and let $T\subseteq\{0,1\}^n$ be a set of output strings. For a unitary $U$ write $R_T(U)=\sum_{y\in T}|\langle y|U|0^n\rangle|^2$. For every depth $l$ and all $j\le k$,
--
--   $$
--   \Big|\mathbb E_{U\sim\mathcal C(l)}\big[R_T(U)^j\big]-\mathbb E_{U\sim\mu_H}\big[R_T(U)^j\big]\Big|\le \big\|\mathcal M^{(k)}_{\mathcal C(l)}-\mathcal M^{(k)}_{\mu_H}\big\|_\diamond ,
--   $$
--
--   the additive design error of $\mathcal C(l)$ at order $k$. This is the moment-transfer step used in Theorem 2.6 (Eq. (14)) and in Eq. (138) of the source: $R_T^j$ is the expectation of the diagonal projector $\Pi_T^{\otimes j}\otimes I^{\otimes(k-j)}$ in the state $(U|0\rangle\langle0|U^\dagger)^{\otimes k}$, and Hölder's inequality bounds the difference by the trace norm of the twirl difference applied to $|0\rangle\langle 0|^{\otimes k}$.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 2.6, Eq. (14), p. 6, and Eq. (138), p. 20

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem design_mass_moments (M l k j : ℕ) (T : Finset (Bits (2 * M))) (hj : j ≤ k) :
    |∫ U, (∑ y ∈ T, ‖U y (zeroBits (2 * M))‖ ^ 2) ^ j ∂circuitLaw M l -
      ∫ U, (∑ y ∈ T, ‖U y (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M)| ≤
      designError (circuitLaw M l) k := by sorry

end BrickworkPorterThomas.Convergence
