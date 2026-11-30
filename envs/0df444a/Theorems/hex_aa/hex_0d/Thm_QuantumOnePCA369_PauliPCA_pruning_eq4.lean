-- Prove2me | Theorems.hex_aa.hex_0d.Thm_QuantumOnePCA369_PauliPCA_pruning_eq4
-- name    : QuantumOnePCA369.PauliPCA.pruning_eq4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:48:13.711053+00:00
-- url     : https://prove2.me/theorems/aa0dd417-5fd3-5a98-af75-0af16686b228
-- title:
--   Equation (4) of Lemma 4.2: second energy bound
-- statement:
--   Let $\sigma=\lambda|v\rangle\langle v|+\nu$ with $\lambda>0$, a vector $|v\rangle$ and $\nu\succeq0$. Let $\hat\sigma=\sigma+\xi$ with $\xi$ Hermitian, let $k\ge1$, let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$, and let $t\ge\operatorname{tr}(\nu)$. Then
--
--   $$\Big(\lambda\langle v|v\rangle-\frac{t}{k}\Big)\,\big\|(I-\Pi)|v\rangle\big\|_2\;\le\;\Big(\Big(\frac{t^2}{k}+2t\|\xi\|_\infty\Big)^{1/2}+2\|\xi\|_\infty\Big)\sqrt{\langle v|v\rangle}.$$
--
--   This is equation (4) in the proof of Lemma 4.2, with $\operatorname{tr}(\nu)$ replaced by any upper bound $t$. It is the second energy bound: when $\lambda\langle v|v\rangle$ dominates $t/k$, the norm of the discarded part of $|v\rangle$, and hence its square, is controlled with only a quadratic dependence on the noise $\|\xi\|_\infty$. Combined with the linear bound (2), it yields Lemma 4.2.
--
--   **Formalization Note** $\|\cdot\|_\infty$ is the $\ell^2$ operator norm `opNorm`, $\|(I-\Pi)v\|_2$ is `Real.sqrt (normSq2 ((1 - Pj).mulVec v))`, and `IsTopKProj` is the top-$k$ eigenprojection predicate.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14), equation (4): $\big(\lambda\langle v|v\rangle-\frac{\operatorname{tr}(\nu)}{k}\big)\|(I-\Pi)|v\rangle\|_2\le\Big(\big(\frac{\operatorname{tr}(\nu)^2}{k}+2\operatorname{tr}(\nu)\|\xi\|_\infty\big)^{1/2}+2\|\xi\|_\infty\Big)\sqrt{\langle v|v\rangle}$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pruning_eq4 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam t : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      0 < lam → ν.PosSemidef → ξ.IsHermitian → 1 ≤ k →
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      (Matrix.trace ν).re ≤ t →
      (lam * normSq2 v - t / k) * Real.sqrt (normSq2 ((1 - Pj).mulVec v)) ≤
        (Real.sqrt (t ^ 2 / k + 2 * t * opNorm ξ) + 2 * opNorm ξ) * Real.sqrt (normSq2 v) := by sorry

end QuantumOnePCA369.PauliPCA
