-- Prove2me | Theorems.hex_d5.hex_25.Thm_HKOT23_GKKT_unit_quadratic_perturbation
-- name    : HKOT23.GKKT.unit_quadratic_perturbation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:25.319965+00:00
-- url     : https://prove2.me/theorems/d5255684-6335-570c-9308-70506835e913
-- title:
--   Quadratic-form perturbation on the unit sphere
-- statement:
--   Let $T:\mathbb C^d\to\mathbb C^d$ be a continuous complex-linear operator, and let $u,v\in\mathbb C^d$ satisfy $\|u\|=\|v\|=1$. Then
--   $$\left|\operatorname{Re}\langle u,Tu\rangle-\operatorname{Re}\langle v,Tv\rangle\right|\le2\|T\|_{\mathrm{op}}\|u-v\|.$$
--   No self-adjointness of $T$ is assumed.
--
--   This controls quadratic forms between nearby unit vectors when extending scalar concentration from a finite net.
-- source:
--   Local proved source: [Solutions/HKOT23QuarterNet.lean, lines 9–26](/home/krivi/internship/lean/Solutions/HKOT23QuarterNet.lean:9) (source module Solutions.HKOT23QuarterNet). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.unit_quadratic_perturbation {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (u v : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    |(inner ℂ u (T u)).re-(inner ℂ v (T v)).re| ≤ 2*‖T‖*‖u-v‖ := by sorry
