-- Prove2me | Theorems.hex_9a.hex_29.Thm_HKOT23_GKKT_density_leading_eigenvalue_exists
-- name    : HKOT23.GKKT.density_leading_eigenvalue_exists
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:34:10.746735+00:00
-- url     : https://prove2.me/theorems/9a292250-832f-5c19-9b32-943129414a76
-- title:
--   A density matrix has a positive leading eigenvalue equal to its norm
-- statement:
--   Let $d\ge1$ and let $\sigma\in M_d(\mathbb C)$ be positive semidefinite with $\operatorname{tr}\sigma=1$. For the eigenvalues $\lambda_j$ in its Hermitian spectral decomposition, there exists $i\in\{0,\ldots,d-1\}$ such that
--   $$\lambda_j\le\lambda_i\quad\text{for all }j,\qquad0<\lambda_i\le1,\qquad\|\sigma\|_{\mathrm{op}}=\lambda_i.$$
--
--   This supplies a leading eigenspace for the rank-one postprocessing of a density estimate.
-- source:
--   Local proved source: [Solutions/HKOT23LeadingEigenvalue.lean, lines 9–37](/home/krivi/internship/lean/Solutions/HKOT23LeadingEigenvalue.lean:9) (source module Solutions.HKOT23LeadingEigenvalue). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.density_leading_eigenvalue_exists {d : ℕ} (hd : 0 < d)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (htrace : σ.trace=1) :
    ∃ i : Fin d, (∀ j, hσ.isHermitian.eigenvalues j ≤ hσ.isHermitian.eigenvalues i) ∧
      0 < hσ.isHermitian.eigenvalues i ∧ hσ.isHermitian.eigenvalues i ≤ 1 ∧
      ‖σ‖=hσ.isHermitian.eigenvalues i := by sorry
