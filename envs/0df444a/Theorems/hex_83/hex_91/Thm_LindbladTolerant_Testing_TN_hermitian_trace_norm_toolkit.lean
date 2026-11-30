-- Prove2me | Theorems.hex_83.hex_91.Thm_LindbladTolerant_Testing_TN_hermitian_trace_norm_toolkit
-- name    : LindbladTolerant.Testing.TN.hermitian_trace_norm_toolkit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:55.181997+00:00
-- url     : https://prove2.me/theorems/83917b3e-13b8-5ee3-8618-95f3fab1c965
-- title:
--   Trace-norm toolkit for Hermitian matrices (used in Lemma 2.8 and Theorem 5.1)
-- statement:
--   Let $\iota$ be a finite index set and write $\|M\|_1=\operatorname{Re}\operatorname{Tr}\sqrt{M^\dagger M}$ for the trace norm of a complex $\iota\times\iota$ matrix. The following standard facts hold.
--
--   1. If $X$ is Hermitian with eigenvalues $\lambda_i$, then $\|X\|_1=\sum_i|\lambda_i|$.
--   2. If $X\succeq0$, then $\|X\|_1=\operatorname{Tr}X$.
--   3. For Hermitian $X,Y$: $\|X+Y\|_1\le\|X\|_1+\|Y\|_1$.
--   4. For real $c$ and any $X$: $\|cX\|_1=|c|\,\|X\|_1$.
--   5. For Hermitian $X$: $|\operatorname{Tr}X|\le\|X\|_1$.
--   6. For Hermitian $X$ and an effect $0\preceq A\preceq I$: $|\operatorname{Tr}(AX)|\le\|X\|_1$, and if moreover $\operatorname{Tr}X=0$ then $|\operatorname{Tr}(AX)|\le\tfrac12\|X\|_1$.
--   7. For Hermitian $X$ and an orthogonal projector $P$: $\|PXP\|_1\le\|X\|_1$.
--   8. For a finite POVM $\{E_a\}$ ($E_a\succeq0$, $\sum_aE_a=I$) and Hermitian $X$: $\sum_a|\operatorname{Tr}(E_aX)|\le\|X\|_1$.
--   9. For a superoperator $g$ on $\iota$ and Hermitian $Y$ on $\iota\times\iota$: $\|(g\otimes\mathrm{Id})(Y)\|_1\le\|g\|_\diamond\,\|Y\|_1$, where $\|g\|_\diamond$ is the diamond norm of Eq. (17).
--
--   These facts are used in the proof of Lemma 2.8 (compression by $\Pi$ does not increase the trace norm) and in the finite-time comparison (106)–(109) of Theorem 5.1.
--
--   **Formalization Note** The trace norm is `QAlgorithms.traceNorm`, defined through the continuous functional calculus; the diamond norm is the supremum of Eq. (17) as defined in the mission's matrix model.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, Eq. (17), proof of Lemma 2.8 (p.15, Eq. (40)) and proof of Theorem 5.1 (p.28, Eqs. (106)-(109))

import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators

namespace LindbladTolerant.Testing.TN

theorem hermitian_trace_norm_toolkit {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∀ (X : Matrix ι ι ℂ) (hX : X.IsHermitian),
      QAlgorithms.traceNorm X = ∑ i, |hX.eigenvalues i|) ∧
    (∀ X : Matrix ι ι ℂ, X.PosSemidef → QAlgorithms.traceNorm X = X.trace.re) ∧
    (∀ X Y : Matrix ι ι ℂ, X.IsHermitian → Y.IsHermitian →
      QAlgorithms.traceNorm (X + Y) ≤ QAlgorithms.traceNorm X + QAlgorithms.traceNorm Y) ∧
    (∀ (c : ℝ) (X : Matrix ι ι ℂ),
      QAlgorithms.traceNorm ((c : ℂ) • X) = |c| * QAlgorithms.traceNorm X) ∧
    (∀ X : Matrix ι ι ℂ, X.IsHermitian → |X.trace.re| ≤ QAlgorithms.traceNorm X) ∧
    (∀ X A : Matrix ι ι ℂ, X.IsHermitian → A.PosSemidef → (1 - A).PosSemidef →
      |(A * X).trace.re| ≤ QAlgorithms.traceNorm X ∧
      (X.trace = 0 → |(A * X).trace.re| ≤ QAlgorithms.traceNorm X / 2)) ∧
    (∀ X P : Matrix ι ι ℂ, X.IsHermitian → P.IsHermitian → P * P = P →
      QAlgorithms.traceNorm (P * X * P) ≤ QAlgorithms.traceNorm X) ∧
    (∀ {κ : Type} [Fintype κ] (E : κ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ),
      (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 → X.IsHermitian →
      ∑ a, |(E a * X).trace.re| ≤ QAlgorithms.traceNorm X) ∧
    (∀ (g : Super ι ι) (Y : Op (ι × ι)), Y.IsHermitian →
      QAlgorithms.traceNorm (tensorId g Y) ≤ diamond g * QAlgorithms.traceNorm Y) := by sorry

end LindbladTolerant.Testing.TN
