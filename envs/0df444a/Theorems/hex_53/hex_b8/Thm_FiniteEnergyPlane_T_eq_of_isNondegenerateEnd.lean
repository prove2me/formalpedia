-- Prove2me | Theorems.hex_53.hex_b8.Thm_FiniteEnergyPlane_T_eq_of_isNondegenerateEnd
-- name    : FiniteEnergyPlane.T_eq_of_isNondegenerateEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T12:36:44.555799+00:00
-- url     : https://prove2.me/theorems/53b8557e-8484-42da-b4ee-88713a816662
-- title:
--   The period of the asymptotic limit of a nondegenerate end is unique
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^{2n+2}$ be a level carrying periodic Reeb orbits, let $u : \mathbb{C} \to \mathbb{R}^{2n+2}$ and let $e(s,t)$ be cylindrical coordinates of an end. If, with the same sign $\varepsilon \neq 0$, the map $u$ is nondegenerately asymptotic along $e$ (in the sense of Definition 2.9) both to a periodic orbit $P = (x, T)$ and to a periodic orbit $Q = (y, T')$, then
--   $$T = T'.$$
--
--   Role: the asymptotic limit of an end has a well-defined period, so bounds on the period proved for one choice of limit apply to any other.
--
--   Formalization note: `IsNondegenerateEnd H u e P ε` asks in particular that $a(s,t) - \varepsilon T s - d \to 0$ uniformly in $t$.
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Definition 2.9

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The period of the asymptotic limit of a nondegenerate end is determined by the end: if `u` is
nondegenerately asymptotic along the same end `e` with the same sign `ε ≠ 0` both to `P` and to `Q`,
then `P` and `Q` have the same period. -/
theorem T_eq_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (e : ℝ → ℝ → ℂ)
    (P Q : ReebOrbit H) (ε : ℝ) (hε : ε ≠ 0) (hP : IsNondegenerateEnd H u e P ε)
    (hQ : IsNondegenerateEnd H u e Q ε) : P.T = Q.T := by
  sorry

end FiniteEnergyPlane
