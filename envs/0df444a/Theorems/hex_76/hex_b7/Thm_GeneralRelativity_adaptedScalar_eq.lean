-- Prove2me | Theorems.hex_76.hex_b7.Thm_GeneralRelativity_adaptedScalar_eq
-- name    : GeneralRelativity.adaptedScalar_eq
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T20:30:17.125229+00:00
-- url     : https://prove2.me/theorems/76b7aece-daf0-5465-ac43-0b2d076f548c
-- title:
--   Scalar curvature of a slicing
-- statement:
--   For a metric in adapted coordinates (lapse one, vanishing shift, $g_{tt}=-1$, $g_{ti}=0$, $g_{ij}=h_{ij}$) with inverse $g^{tt}=-1$, $g^{ti}=0$, $g^{ij}=h^{ij}$, extrinsic curvature $K_{ij}=-\tfrac12\partial_th_{ij}$ and trace $K=K^{i}{}_{i}$, the scalar curvature of spacetime is $${}^{4}R = {}^{3}R + K^2 - K_{ij}K^{ij} - \partial_t K - \sum_{ij}h^{ij}\partial_tK_{ij}.$$ The last two terms are the two ways of writing the time derivative of the trace, taken termwise so that no differentiability of $h$ is needed; from metric compatibility they coincide and the identity collapses to ${}^{4}R = {}^{3}R + K^2 + K_{ij}K^{ij} - 2\partial_tK$. This is the Hamiltonian constraint side of the decomposition: it expresses the curvature of spacetime through data on a single slice.
-- source:
--   Wald, General Relativity (1984), §10.2; Poisson, A Relativist's Toolkit (2004), §3.3; source file Gravitation/AdaptedSlicing.lean of the Physlib gravity branch

import Mathlib
import Definitions.hex_72.hex_bb.Def_AdaptedSlicing

theorem GeneralRelativity.adaptedScalar_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) :
    adaptedScalar h ginv x
      = spatialScalar h hinv x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m) ^ 2
        - ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
            * extrinsicCurvatureMixed h ginv hinv x m k
        - extrinsicCurvatureTraceDeriv h ginv hinv 0 x
        - extrinsicCurvatureTraceDerivSpatial h ginv hinv x := by sorry
