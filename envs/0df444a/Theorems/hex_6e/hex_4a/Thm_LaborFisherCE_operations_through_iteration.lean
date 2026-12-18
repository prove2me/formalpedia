-- Prove2me | Theorems.hex_6e.hex_4a.Thm_LaborFisherCE_operations_through_iteration
-- name    : LaborFisherCE.operations_through_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:27:50.04553+00:00
-- url     : https://prove2.me/theorems/6e4a540c-a53f-5215-b81b-be9c7f8b7c26
-- title:
--   Polynomial operation count through any iteration of Algorithm 1
-- statement:
--   In a linear labor market satisfying the standing assumptions and Assumption 1, let $s$ be any reachable state for a positive threshold and $\lambda<1$. With the unit-cost accounting of Algorithm 1, the cumulative operation count satisfies
--   $$
--   \mathrm{ops}(s)\le(n+m+1)(k+1)^3\bigl(8(n+m)k+4\bigr)\bigl(\mathrm{iter}(s)+1\bigr).
--   $$
--   This explicit polynomial implements the per-iteration bound in Lemma 3 and covers states partway through an iteration.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, https://arxiv.org/pdf/2606.15060v1, Section 4, Lemma 3 p. 13 and Appendix D.2 p. 31. The explicit polynomial specializes the operation charges in the mission definition.

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset

theorem LaborFisherCE.operations_through_iteration {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (eps lam : ℝ) (heps : 0<eps) (hlam : lam<1) (s : AlgState n m k)
    (hs : Reachable M eps lam s) :
    s.ops ≤ opsPerStep n m k * ((8*((n+m)*k)+4)*(s.iter+1)) := by sorry
