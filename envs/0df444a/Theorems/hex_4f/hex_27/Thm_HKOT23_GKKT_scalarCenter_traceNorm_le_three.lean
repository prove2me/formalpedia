-- Prove2me | Theorems.hex_4f.hex_27.Thm_HKOT23_GKKT_scalarCenter_traceNorm_le_three
-- name    : HKOT23.GKKT.scalarCenter_traceNorm_le_three
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:31.211152+00:00
-- url     : https://prove2.me/theorems/4f270a7e-d712-5345-b8b3-6138514fdf17
-- title:
--   Trace norm bound for the centered pure-state test matrix
-- statement:
--   Let $d\in\mathbb N$ and let $u,z\in\mathbb C^d$ be unit vectors. Define
--   $$B_{u,z}=zz^*-\frac{1+|\langle u,z\rangle|^2}{d+1}I_d.$$
--
--   Then $\|B_{u,z}\|_1\le3$. This is the pure-state centered-test-matrix bound used in the GKKT scalar Bernstein moment calculation.
-- source:
--   Local Lean source: `Solutions/HKOT23GKKTScalarCenter.lean`, lines 27–50 (module `Solutions.HKOT23GKKTScalarCenter`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.scalarCenter_traceNorm_le_three {d : ℕ} (u z : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (hz : ‖z‖=1) : WildeQIT.traceNorm (HKOT23.GKKT.scalarCenter u z) ≤ 3 := by sorry
