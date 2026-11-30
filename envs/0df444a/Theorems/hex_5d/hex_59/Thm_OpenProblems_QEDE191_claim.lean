-- Prove2me | Theorems.hex_5d.hex_59.Thm_OpenProblems_QEDE191_claim
-- name    : OpenProblems.QEDE191.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:14.325043+00:00
-- url     : https://prove2.me/theorems/5d59d99f-7eaa-50d0-b0d5-9adf1256f64e
-- title:
--   Do two triangular 2×2 matrices generate a free semigroup? Decide it
-- statement:
--   For $\lambda,\mu\in\mathbb Q$ let $D_\lambda=\begin{pmatrix}\lambda&0\\0&1\end{pmatrix}$, $T_\mu=\begin{pmatrix}\mu&1\\0&1\end{pmatrix}$, and let $\phi_{\lambda,\mu}:\{0,1\}^*\to M_2(\mathbb Q)$ be the monoid morphism with $0\mapsto D_\lambda$ and $1\mapsto T_\mu$. Let $\Phi=\{(\lambda,\mu)\in\mathbb Q^2:\phi_{\lambda,\mu}\text{ is injective}\}$. Determine whether $\Phi$ is a decidable (recursive) subset of $\mathbb Q^2$. A proof of either answer settles the problem.
-- source:
--   QED open problem QED-E191, https://floration.github.io/QED/#QED-E191

import Mathlib
import Definitions.hex_c6.hex_40.Def_QED_E191

namespace OpenProblems.QEDE191
theorem claim : Claim := by sorry
end OpenProblems.QEDE191
