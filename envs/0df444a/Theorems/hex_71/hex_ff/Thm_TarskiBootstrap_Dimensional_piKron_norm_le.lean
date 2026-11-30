-- Prove2me | Theorems.hex_71.hex_ff.Thm_TarskiBootstrap_Dimensional_piKron_norm_le
-- name    : TarskiBootstrap.Dimensional.piKron_norm_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:47:05.145396+00:00
-- url     : https://prove2.me/theorems/71ff4c57-6cef-5461-9b34-89d2acc7483f
-- title:
--   Norm of a finite tensor product is at most the product of norms
-- statement:
--   Let $\iota$ and $S$ be finite index sets and, for each $j \in \iota$, let $M_j \in \mathbb R^{S\times S}$. Their tensor product is the matrix $\bigotimes_{j} M_j$ indexed by tuples $f,g \in S^{\iota}$, with entries
--
--   $$
--   \Big(\bigotimes_{j\in\iota} M_j\Big)[f,g] = \prod_{j\in\iota} M_j[f_j, g_j].
--   $$
--
--   Then its Euclidean operator norm satisfies
--
--   $$
--   \Big\|\bigotimes_{j\in\iota} M_j\Big\| \le \prod_{j\in\iota} \|M_j\|.
--   $$
--
--   The source uses this estimate (in fact with equality) for the tensor products defining the matrices $\Gamma_i$, $Q_i$ and $E_i$ in the spectral analysis of the chain construction.
--
--   **Formalization Note** All norms are operator norms of `Matrix.toEuclideanCLM`.
-- source:
--   Li, Ma, Yang, Zhao, arXiv:2610.16209 (STOC 2027 #6), equation (3.5), p. 12 and its use in (3.17) and in the proof of Lemma 3.7, pp. 14–15

import Mathlib

open scoped Matrix

namespace TarskiBootstrap.Dimensional

/-- Submultiplicativity of the Euclidean operator norm for finite tensor products
(equation (3.5), p. 12): the tensor product of the matrices `M j` has norm at most
the product of their norms. -/
theorem piKron_norm_le {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (M : ι → Matrix S S ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fun f g => ∏ j, M j (f j) (g j)) : Matrix (ι → S) (ι → S) ℝ)‖ ≤
      ∏ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M j)‖ := by sorry

end TarskiBootstrap.Dimensional
