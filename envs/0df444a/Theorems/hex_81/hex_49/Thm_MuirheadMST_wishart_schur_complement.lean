-- Prove2me | Theorems.hex_81.hex_49.Thm_MuirheadMST_wishart_schur_complement
-- name    : MuirheadMST.wishart_schur_complement
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T13:00:13.577044+00:00
-- url     : https://prove2.me/theorems/814979ea-9d13-5064-ad6f-f1fa98520a02
-- title:
--   Theorem 3.2.10: the Schur complement $A_{11\cdot2}\sim W_k(n-m+k,\Sigma_{11\cdot2})$, independent of $(A_{12},A_{22})$
-- statement:
--   Let $A\sim W_m(n,\Sigma)$ with $\Sigma$ positive definite and $n\ge m=k+l$, partitioned as
--   $$A=\begin{pmatrix}A_{11}&A_{12}\\A_{21}&A_{22}\end{pmatrix},\qquad A_{11}\ \text{of size }k\times k,$$
--   and similarly for $\Sigma$. Then the Schur complement $A_{11\cdot2}=A_{11}-A_{12}A_{22}^{-1}A_{21}$ satisfies
--   $$A_{11\cdot2}\sim W_k\big(n-m+k,\ \Sigma_{11\cdot2}\big),$$
--   and $A_{11\cdot2}$ is independent of $(A_{12},A_{22})$.
--
--   Theorem 3.2.10 of the source also gives the joint law of $A_{12}$ and $A_{22}$; this statement covers the law of the Schur complement and its independence, which is the part used for inverse projections.
--
--   **Formalization Note** Independence is stated as an equality of laws: the joint law of $A_{11\cdot2}$ and $(A_{12},A_{22})$ equals the product of $W_k(n-m+k,\Sigma_{11\cdot2})$ and the law of $(A_{12},A_{22})$. In Lean $m=k+l$ and the degrees of freedom are written $n-l$.
-- source:
--   R. J. Muirhead, Aspects of Multivariate Statistical Theory, Wiley, 1982 (reprinted 2005, same pagination), https://doi.org/10.1002/9780470316559, §3.2.3 'Some Properties of the Wishart Distribution', pp. 91-99 (exact page within the section unconfirmed), Theorem 3.2.10 (the law of A11·2 and its independence of (A12, A22))

import Mathlib
import Definitions.hex_de.hex_8e.Def_MuirheadMST_Wishart
import Definitions.hex_77.hex_91.Def_MuirheadMST_WishartBlocks

open MeasureTheory ProbabilityTheory

namespace MuirheadMST

theorem wishart_schur_complement (k l n : ℕ) (hn : k + l ≤ n)
    (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hS : S.PosDef) :
    (wishart (k + l) n S).map
        (fun A => (Matrix.of.symm (schur11 (Matrix.of A)),
          (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A))))) =
      (wishart k (n - l) (schur11 S)).prod
        ((wishart (k + l) n S).map
          (fun A => (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A))))) := by
  sorry

end MuirheadMST
