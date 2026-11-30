-- Prove2me | Theorems.hex_86.hex_fc.Thm_TeschlODE_LocalBehavior_HG_hyperbolic_projection
-- name    : TeschlODE.LocalBehavior.HG.hyperbolic_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T09:20:55.482727+00:00
-- url     : https://prove2.me/theorems/86fc9d70-b5be-407c-8e41-a9ab20218d7c
-- title:
--   Hyperbolic splitting: a spectral projection $P$ with $e^{tA}P \to 0$ and $e^{-tA}(1-P) \to 0$
-- statement:
--   Let $A$ be a real $n\times n$ matrix which is hyperbolic for flows: no (complex) eigenvalue $\alpha_j$ of $A$ has real part zero. Then there is a real $n\times n$ matrix $P$ such that
--
--   1. $P^2 = P$ ($P$ is a projection),
--   2. $PA = AP$,
--   3. $e^{tA}P \to 0$ as $t \to +\infty$, and
--   4. $e^{-tA}(I - P) \to 0$ as $t \to +\infty$.
--
--   Here $e^{tA}$ is the matrix exponential, and the limits are entrywise (equivalently, in any matrix norm).
--
--   The matrix $P$ is the spectral projection of $\mathbb{R}^n = E^+ \oplus E^-$ onto the stable subspace $E^+$ (the real vectors in the sum of the generalized eigenspaces for eigenvalues with $\operatorname{Re}\alpha_j<0$) along the unstable subspace $E^-$ (generalized eigenspaces with $\operatorname{Re}\alpha_j>0$), cf. Teschl (9.2). Properties 3 and 4 are the qualitative form of the exponential estimates (9.4) of Theorem 9.2: the linear flow contracts $E^+$ in forward time and $E^-$ in backward time. In the proof of the Hartman–Grobman theorem this provides, for a suitable time $\tau>0$, the contraction estimates $\|e^{\tau A}P\| \le \tfrac14$ and $\|e^{-\tau A}(I-P)\| \le \tfrac14$ that replace the adapted norm of Lemma 9.7.
--
--   **Formalization Note** Eigenvalues are those of the complexified matrix (the platform definition `eigenvalues`); the limits are taken in the product topology of `Matrix (Fin n) (Fin n) ℝ`, and `-t • A` means $(-t)A$.
-- source:
--   Teschl, Ordinary Differential Equations and Dynamical Systems (author's preliminary version of AMS GSM 140, 2012), §9.1, p. 253, Eq. (9.2) and p. 254, Theorem 9.2 (the splitting $\mathbb{R}^n = E^+ \oplus E^-$ for a hyperbolic matrix and the decay of $e^{tA}$ on $E^\pm$); used in the proof of Theorem 9.9, p. 264

import Mathlib
import Definitions.hex_4d.hex_81.Def_TeschlODE_LocalBehavior_eigenvalues

namespace TeschlODE.LocalBehavior.HG

theorem hyperbolic_projection {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hhyp : ∀ z ∈ TeschlODE.LocalBehavior.eigenvalues A, z.re ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P * P = P ∧ P * A = A * P ∧
      Filter.Tendsto (fun t : ℝ => NormedSpace.exp (t • A) * P) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ => NormedSpace.exp (-t • A) * (1 - P)) Filter.atTop (nhds 0) := by sorry

end TeschlODE.LocalBehavior.HG
