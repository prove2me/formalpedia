-- Prove2me | Theorems.hex_89.hex_34.Thm_HKOT23_GKKT_traceNorm_le_two_operatorNorm_of_positive_unique
-- name    : HKOT23.GKKT.traceNorm_le_two_operatorNorm_of_positive_unique
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:38:01.761569+00:00
-- url     : https://prove2.me/theorems/89344c06-7dab-5ca5-a0d0-ead7ce4471a4
-- title:
--   Trace norm is at most twice the operator norm with one positive eigenvalue
-- statement:
--   Let $D\in M_d(\mathbb C)$ be Hermitian with $\operatorname{tr}D=0$. Suppose that, for its spectrally indexed eigenvalues, $\lambda_i(D)>0$ and $\lambda_j(D)>0$ imply $i=j$. Then
--   $$\|D\|_1\le2\|D\|_{\mathrm{op}}.$$
--
--   This converts an operator-norm estimate into trace-norm error for trace-zero differences with a rank-one positive part.
-- source:
--   Local proved source: [Solutions/HKOT23PureStateTraceBound.lean, lines 40–83](/home/krivi/internship/lean/Solutions/HKOT23PureStateTraceBound.lean:40) (source module Solutions.HKOT23PureStateTraceBound). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.traceNorm_le_two_operatorNorm_of_positive_unique {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℂ) (hD : D.IsHermitian) (htrace : D.trace=0)
    (huniq : ∀ i j : Fin d, 0 < hD.eigenvalues i → 0 < hD.eigenvalues j → i=j) :
    WildeQIT.traceNorm D ≤ 2*‖D‖ := by sorry
