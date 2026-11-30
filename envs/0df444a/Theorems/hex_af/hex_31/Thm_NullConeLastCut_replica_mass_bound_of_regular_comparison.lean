-- Prove2me | Theorems.hex_af.hex_31.Thm_NullConeLastCut_replica_mass_bound_of_regular_comparison
-- name    : NullConeLastCut.replica_mass_bound_of_regular_comparison
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:49:10.771078+00:00
-- url     : https://prove2.me/theorems/af319aa6-7aac-5729-9c5a-ea736b2be276
-- title:
--   A cutoff-uniform reflected mass bound from one-sided replica comparisons
-- statement:
--   On the nonempty finite cut sets $P$ of a nonempty type, let $Z_1(P),Z_2(P),U(P),V(P)$ be real-valued masses. Suppose $0<Z_1(P)$ and $Z_2(P)\le Z_1(P)$. Let $K,k,\rho>0$ be independent of the cut and assume
--
--   $$
--   Z_1(P)\le K U(P),\qquad k V(P)\le Z_2(P),\qquad \rho U(P)^2\le V(P).
--   $$
--
--   Then $Z_1(P)\le K^2/(k\rho)$ on every nonempty finite cut. In the physical application $Z_1,Z_2$ are the exact one- and two-copy reflected masses, while $U,V$ are their regular-saddle analogues.
-- source:
--   Comparison criterion for V. Chandrasekaran, arXiv:2611.34924v1, Appendix D.3, Eqs. (D.47)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E47; see also https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/blob/44df2c1e4915c0e654dd5907d91b775e83f31326/phase2/RECHECK.md#L62-L96

import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

theorem NullConeLastCut.replica_mass_bound_of_regular_comparison
    {Cycle : Type*} [Nonempty Cycle]
    (Z1 Z2 U V : Finset Cycle → ℝ) {K k rho : ℝ}
    (hK : 0 < K) (hk : 0 < k) (hrho : 0 < rho)
    (comparison : ∀ P : Finset Cycle, P.Nonempty →
      0 < Z1 P ∧ Z2 P ≤ Z1 P ∧ Z1 P ≤ K * U P ∧
      k * V P ≤ Z2 P ∧ rho * (U P) ^ 2 ≤ V P) :
    ∀ P : Finset Cycle, P.Nonempty → Z1 P ≤ K ^ 2 / (k * rho) := by sorry
