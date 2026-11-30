-- Prove2me | Theorems.hex_70.hex_c4.Thm_CaiZhuInfo_Matrix_matrix_prediction_bound
-- name    : CaiZhuInfo.Matrix.matrix_prediction_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:41.050598+00:00
-- url     : https://prove2.me/theorems/70c47a32-d25f-48bc-9fec-a408a872516a
-- title:
--   Matrix prediction bound at a fixed transcript
-- statement:
--   Let $F$ be a finite field with $q=|F|$, $L_q=\log_2q$, let $m\ge1$ and $1\le t\le s$. Let $X$ and $Y$ be independent random matrices on $F^{t\times m}$ and $F^{s\times m}$ with arbitrary laws $P_X,P_Y$, and let $z:F^{s\times m}\to F^{t\times s}$ be any decoder, with error
--   $$\eta=\Pr[z(Y)\ne XY^\top].$$
--   Then
--   $$D(P_X\|U_{F^{t\times m}})+D(P_Y\|U_{F^{s\times m}})\ \ge\ mtL_q\Big(1-\frac{q^{ts}}{q^{ts}-1}\eta\Big)-c_0\,\kappa_{q,t,s},$$
--   and if $\eta=0$ the left side is at least $mtL_q$. Here $c_0=\log_2(16+8\sqrt2)$ and $\kappa_{q,t,s}=\mathbb E_{\Lambda}\,t/\operatorname{rank}\Lambda$ with $\Lambda$ uniform over nonzero $t\times s$ matrices.
--
--   This is the per-transcript inequality (41)–(42) in the proof of Theorem 1.2: test the output with a uniform nonzero $\Lambda$, factor $\Lambda=L^\top R$ through full-row-rank matrices, apply the inner-product prediction bound to the projected inputs $LX,RY$, and control their divergences by the rank-normalized entropy projection inequality.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, proof of Theorem 1.2, §6.3 pp.21–23, eqs. (37)–(41) and the zero-error paragraph p.23

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem matrix_prediction_bound {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s)
    (p : PMF (Mat F t m)) (q : PMF (Mat F s m)) (z : Mat F s m → Mat F t s) :
    let η : ℝ := mean p (fun X => mean q (fun Y => if z Y = matrixProduct X Y then 0 else 1))
    let Q : ℝ := (Fintype.card F : ℝ) ^ (t * s)
    ((m : ℝ) * t * logTwo (Fintype.card F) * (1 - Q / (Q - 1) * η) - c₀ * kappa F t s ≤
      uniformDivergence p + uniformDivergence q) ∧
    (η = 0 → (m : ℝ) * t * logTwo (Fintype.card F) ≤
      uniformDivergence p + uniformDivergence q) := by sorry

end CaiZhuInfo.Matrix
