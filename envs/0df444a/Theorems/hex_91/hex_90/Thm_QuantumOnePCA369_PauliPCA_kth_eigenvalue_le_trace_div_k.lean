-- Prove2me | Theorems.hex_91.hex_90.Thm_QuantumOnePCA369_PauliPCA_kth_eigenvalue_le_trace_div_k
-- name    : QuantumOnePCA369.PauliPCA.kth_eigenvalue_le_trace_div_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:48.441221+00:00
-- url     : https://prove2.me/theorems/9190f18c-973a-5d5b-9ad8-78b6e920a66d
-- title:
--   $\lambda_k(\nu)\le\mathrm{tr}(\nu)/k$ for $\nu\succeq0$ (Lemma 4.2)
-- statement:
--   Let $\nu$ be a positive semidefinite $d\times d$ complex matrix with eigenvalues $\lambda_1(\nu)\ge\lambda_2(\nu)\ge\dots\ge\lambda_d(\nu)\ge0$ listed in decreasing order. Then for every $1\le k\le d$,
--
--   $$k\,\lambda_k(\nu)\ \le\ \mathrm{tr}(\nu),\qquad\text{i.e.}\qquad \lambda_k(\nu)\le\frac{\mathrm{tr}(\nu)}{k}.$$
--
--   This is the last step of the eigenvalue estimate $\lambda_{k+1}(\hat\sigma)\le\mathrm{tr}(\nu)/k+\|\xi\|_\infty$ in the proof of Lemma 4.2: after Weyl's inequality and rank-one interlacing reduce to $\lambda_k(\nu)$, the trace bound controls the $k$-th eigenvalue of the non-spike part.
--
--   **Formalization Note** Mathlib's `eigenvalues₀` lists the eigenvalues in decreasing order indexed by `Fin d` starting from $0$, so index $i$ corresponds to $k=i+1$; $\mathrm{tr}(\nu)$ is the real part of the trace.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "By Weyl's inequality and rank-1 interlacing, $\lambda_{k+1}(\hat\sigma)\le\lambda_{k+1}(\sigma)+\|\xi\|_\infty\le\lambda_k(\nu)+\|\xi\|_\infty\le\frac{\mathrm{tr}(\nu)}{k}+\|\xi\|_\infty$." (last inequality $\lambda_k(\nu)\le\mathrm{tr}(\nu)/k$)

import Mathlib

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem kth_eigenvalue_le_trace_div_k :
    ∀ {d : ℕ} (ν : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef) (i : Fin (Fintype.card (Fin d))), ((i : ℕ) + 1 : ℝ) * hν.isHermitian.eigenvalues₀ i ≤ ν.trace.re := by sorry

end QuantumOnePCA369.PauliPCA
