-- Prove2me | Theorems.hex_89.hex_01.Thm_TarskiBootstrap_Dimensional_norm_submatrix_equiv
-- name    : TarskiBootstrap.Dimensional.norm_submatrix_equiv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:47:07.982212+00:00
-- url     : https://prove2.me/theorems/89019eb8-e668-55fb-8f8f-202904daae3e
-- title:
--   Operator norm is invariant under simultaneous relabelling
-- statement:
--   Let $\iota$ and $\kappa$ be finite index sets, let $M \in \mathbb R^{\iota\times\iota}$, and let $e : \kappa \to \iota$ be a bijection. Define the relabelled matrix $M_e \in \mathbb R^{\kappa \times \kappa}$ by $M_e[a,b] = M[e(a), e(b)]$. Then
--
--   $$
--   \|M_e\| = \|M\|,
--   $$
--
--   where both sides are Euclidean operator norms.
--
--   This justifies transferring spectral bounds proved for matrices indexed by tuples $(f_1,\dots,f_t) \in F^t$ to the same matrices indexed by the image family $C_t(F^t)$, as done in Section 3.2 of the source.
--
--   **Formalization Note** $M_e$ is `M.submatrix e e`, and norms are those of `Matrix.toEuclideanCLM`.
-- source:
--   Li, Ma, Yang, Zhao, arXiv:2610.16209 (STOC 2027 #6), Section 3.2, p. 12: indexing C_t(F^t) by tuples via the injectivity of C_t (Lemma 3.3)

import Mathlib

open scoped Matrix

namespace TarskiBootstrap.Dimensional

/-- Relabelling rows and columns by the same bijection preserves the Euclidean operator norm. -/
theorem norm_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix e e)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by sorry

end TarskiBootstrap.Dimensional
