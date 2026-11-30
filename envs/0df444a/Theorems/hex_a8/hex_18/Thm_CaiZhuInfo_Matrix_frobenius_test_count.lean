-- Prove2me | Theorems.hex_a8.hex_18.Thm_CaiZhuInfo_Matrix_frobenius_test_count
-- name    : CaiZhuInfo.Matrix.frobenius_test_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:20.46208+00:00
-- url     : https://prove2.me/theorems/a818ba6b-d0bb-4dbb-9586-8e2e3a7a8c71
-- title:
--   Number of nonzero linear tests detecting a nonzero error matrix
-- statement:
--   Let $F$ be a finite field with $q=|F|$ and let $E\in F^{t\times s}$ be a nonzero matrix. Writing $\langle\Lambda,E\rangle_F=\sum_{i,j}\Lambda_{ij}E_{ij}$, the number of nonzero test matrices that detect $E$ is
--   $$\#\{\Lambda\in F^{t\times s}:\Lambda\ne0,\ \langle\Lambda,E\rangle_F\ne0\}=(q-1)\,q^{ts-1}.$$
--
--   Indeed $\Lambda\mapsto\langle\Lambda,E\rangle_F$ is a nonzero linear functional on the $ts$-dimensional space $F^{t\times s}$, so its kernel has $q^{ts-1}$ elements. Averaging over a uniform nonzero test therefore turns a matrix error probability $\eta$ into a scalar error probability $\eta\,(q-1)q^{ts-1}/(q^{ts}-1)$, eq. (37).
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, proof of Theorem 1.2, §6.3 p.21, eq. (37) and the sentence before it

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem frobenius_test_count {F : Type} [Field F] [Fintype F]
    (t s : ℕ) (E : Mat F t s) (hE : E ≠ 0) :
    ((Finset.univ.filter fun Λ : Mat F t s => Λ ≠ 0 ∧ frobenius Λ E ≠ 0).card : ℝ) =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (t * s - 1) := by sorry

end CaiZhuInfo.Matrix
