-- Prove2me | Theorems.hex_52.hex_f4.Thm_HKOT23_TraceMoments_even_trace_bounds
-- name    : HKOT23.TraceMoments.even_trace_bounds
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:38:32.343151+00:00
-- url     : https://prove2.me/theorems/52f4c87b-4a76-54fd-96eb-5bd0708dfba3
-- title:
--   Even traces of a Hermitian matrix bound its operator norm
-- statement:
--   Let $n\ge1$, let $A\in M_n(\mathbb C)$ be Hermitian, and let $p\in\mathbb N$. Then
--   $$\|A\|_{\mathrm{op}}^{2p}\le\operatorname{Re}\operatorname{tr}(A^{2p})\le n\|A\|_{\mathrm{op}}^{2p}.$$
--   The assertion includes $p=0$.
--
--   These inequalities connect even trace moments, operator moments, and tail estimates for Hermitian estimator errors.
-- source:
--   Local proved source: [Solutions/HKOT23TraceMoments.lean, lines 34–61](/home/krivi/internship/lean/Solutions/HKOT23TraceMoments.lean:34) (source module Solutions.HKOT23TraceMoments). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Mathlib
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.TraceMoments
end HKOT23.TraceMoments
open HKOT23.TraceMoments

theorem HKOT23.TraceMoments.even_trace_bounds {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (p : ℕ) :
    norm A^(2*p) ≤ (Matrix.trace (A^(2*p))).re ∧
      (Matrix.trace (A^(2*p))).re ≤ (n:ℝ)*norm A^(2*p) := by sorry
