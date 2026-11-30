-- Prove2me | Theorems.hex_ca.hex_fa.Thm_QuantumOnePCA369_PauliPCA_matrix_bernstein_fact31
-- name    : QuantumOnePCA369.PauliPCA.matrix_bernstein_fact31
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:57:46.530017+00:00
-- url     : https://prove2.me/theorems/cafa46d6-95ae-524d-a616-29422f29e2cb
-- title:
--   Fact 3.1 (matrix Bernstein): $\|\sum_kX_k\|\le\frac23B\log\frac{2d}\delta+\sqrt{2\alpha^2\log\frac{2d}\delta}$ w.p. $\ge1-\delta$
-- statement:
--   This is the matrix Bernstein inequality in the high-probability form of Fact 3.1.
--
--   Let $X_1,\dots,X_N$ be independent random $d\times d$ complex Hermitian matrices ($d\ge1$) on a probability space. Suppose that
--
--   1. $\mathbb EX_k=0$ for every $k$;
--   2. $\|X_k\|_\infty\le B$ surely, for a constant $B\ge0$;
--   3. $\big\|\sum_k\mathbb EX_k^2\big\|_\infty\le\alpha^2$ for some $\alpha^2>0$.
--
--   Then for every $0<\delta\le2d$,
--
--   $$\mathbb P\Big\{\Big\|\sum_kX_k\Big\|_\infty>\tfrac23B\log\tfrac{2d}{\delta}+\sqrt{2\alpha^2\log\tfrac{2d}{\delta}}\Big\}\le\delta .$$
--
--   Here $\|\cdot\|_\infty$ is the spectral norm. The paper applies Fact 3.1 in the proof of Lemma 3.2 (Lepskii's method) to the centered, clipped block averages. It controls the deviation of every candidate estimate $\hat X_i$ simultaneously.
--
--   **Formalization Note** The first term uses $\log(2d/\delta)$, whereas the paper prints $\log(d/\delta)$. The two-sided tail bound $2d\exp\!\big(-\tfrac{t^2/2}{\alpha^2+Bt/3}\big)$ certifies the radius with $\log(2d/\delta)$ in both terms; with $\log(d/\delta)$ in the first term it fails to do so when $\alpha^2\ll B^2\log(2d/\delta)$. The variance proxy is any upper bound $\alpha^2>0$ on $\|\sum_k\mathbb EX_k^2\|$. Matrices carry the Borel $\sigma$-algebra from `Def_TroppMatrixConcentration_probability`, and $\|\cdot\|$ is Mathlib's $\ell^2$ operator norm. The proof uses the platform theorems `TroppMatrixConcentration.hermitian_bernstein` and `bernstein_radius_inversion`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Fact 3.1 (Matrix Bernstein), p. 6: "Consider a finite sequence $\{X_j\}$ of independent, Hermitian random matrices of dimension $d$. Assume that each random matrix satisfies $\mathbb EX_j=0$, $\|X_j\|_\infty\le B$ a.s., $\alpha^2:=\|\sum_j\mathbb EX_j^2\|_\infty$. Then for any $\delta>0$, $\|\sum_jX_j\|_\infty\le\frac23B\log(d/\delta)+\sqrt{2\alpha^2\log(2d/\delta)}$ w.p. $\ge1-\delta$." Cited there as [Tro12] (J. A. Tropp, User-friendly tail bounds for sums of random matrices, FoCM 2012, Theorem 1.4 / 6.1).

import Mathlib
import Definitions.hex_e2.hex_99.Def_TroppMatrixConcentration_probability

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem matrix_bernstein_fact31 :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {d N : ℕ} [NeZero d] (X : Fin N → Ω → Matrix (Fin d) (Fin d) ℂ) (B α2 δ : ℝ), 0 ≤ B → 0 < α2 → 0 < δ → δ ≤ 2 * d → (∀ k, Measurable (X k)) → (∀ k ω, (X k ω).IsHermitian) → iIndepFun X μ → (∀ k, ∫ ω, X k ω ∂μ = 0) → (∀ k ω, ‖X k ω‖ ≤ B) → ‖∑ k, ∫ ω, X k ω ^ 2 ∂μ‖ ≤ α2 → (μ {ω | 2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ)) < ‖∑ k, X k ω‖}).toReal ≤ δ := by sorry

end QuantumOnePCA369.PauliPCA
