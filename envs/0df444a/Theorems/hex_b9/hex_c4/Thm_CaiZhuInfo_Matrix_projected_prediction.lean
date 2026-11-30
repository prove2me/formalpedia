-- Prove2me | Theorems.hex_b9.hex_c4.Thm_CaiZhuInfo_Matrix_projected_prediction
-- name    : CaiZhuInfo.Matrix.projected_prediction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:21.078635+00:00
-- url     : https://prove2.me/theorems/b9c4db58-d7ec-4d54-a88e-d75ef68d1902
-- title:
--   Prediction bound for projected inputs with a decoder using the full input
-- statement:
--   Let $F$ be a finite field with $q=|F|$, $L_q=\log_2q$, and let $d,m\ge1$. Let $X$ and $Y$ be independent random matrices on $F^{t\times m}$ and $F^{s\times m}$ with laws $P_X,P_Y$, let $L\in F^{d\times t}$, $R\in F^{d\times s}$ be fixed matrices, and let $w:F^{s\times m}\to F$ be a decoder that may use the whole of $Y$. Put
--   $$\eta=\Pr\big[w(Y)\ne\langle LX,RY\rangle_F\big],\qquad \langle A,B\rangle_F=\sum_{i,j}A_{ij}B_{ij}.$$
--   Then the laws of the projected inputs $LX$ and $RY$ on $F^{d\times m}$ satisfy
--   $$D(P_{LX}\|U_{F^{d\times m}})+D(P_{RY}\|U_{F^{d\times m}})\ \ge\ dmL_q\Big(1-\frac{q}{q-1}\eta\Big)-c_0,$$
--   and if $\eta=0$ the left side is at least $dmL_q$, where $c_0=\log_2(16+8\sqrt2)$.
--
--   The target depends on $Y$ only through $RY$, and given $RY$ the rest of $Y$ is independent of $LX$, so replacing $w$ by a most likely value of the target given $RY$ cannot increase the error; Corollary 5.3 (and Lemma 5.4 at zero error) then apply to the inner product of the projected inputs viewed as vectors in $F^{dm}$.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, proof of Theorem 1.2, §6.3 p.22 (projected inputs) and Lemma D.1 proof, App. D.2 pp.32–33; Corollary 5.3 and Lemma 5.4

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem projected_prediction {F : Type} [Field F] [Fintype F]
    (d t s m : ℕ) (hd : 0 < d) (hm : 0 < m) (L : Mat F d t) (R : Mat F d s)
    (p : PMF (Mat F t m)) (q : PMF (Mat F s m)) (w : Mat F s m → F) :
    let η : ℝ := mean p (fun X => mean q (fun Y =>
      if w Y = frobenius (L * X) (R * Y) then 0 else 1))
    ((d : ℝ) * m * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * η) - c₀ ≤
      uniformDivergence (projectedLaw L p) + uniformDivergence (projectedLaw R q)) ∧
    (η = 0 → (d : ℝ) * m * logTwo (Fintype.card F) ≤
      uniformDivergence (projectedLaw L p) + uniformDivergence (projectedLaw R q)) := by sorry

end CaiZhuInfo.Matrix
