-- Prove2me | Theorems.hex_83.hex_d4.Thm_GeneralRelativity_adaptedRiemann_spatial
-- name    : GeneralRelativity.adaptedRiemann_spatial
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T20:26:01.309486+00:00
-- url     : https://prove2.me/theorems/83d4d4a6-6ae8-5cc0-97aa-6aee141daa57
-- title:
--   Gauss relation: spatial part of the curvature of a slicing
-- statement:
--   Write a metric in adapted coordinates for a slicing (lapse one, vanishing shift, $g_{tt}=-1$, $g_{ti}=0$, $g_{ij}=h_{ij}$) with inverse $g^{tt}=-1$, $g^{ti}=0$, $g^{ij}=h^{ij}$, and let $K_{ij}=-\tfrac12\partial_t h_{ij}$ be its extrinsic curvature. Then the purely spatial components of the four-dimensional Riemann tensor are the Riemann tensor of the spatial metric plus a quadratic term in the extrinsic curvature: $${}^{4}R^{i}{}_{jkl} = {}^{3}R^{i}{}_{jkl} + K^{i}{}_{k}K_{jl} - K^{i}{}_{l}K_{jk}.$$ This is the Gauss relation: the curvature a slice inherits from spacetime is its own intrinsic curvature corrected by how the slice bends inside spacetime. It holds at every point where the coordinate derivatives defining the symbols exist; no smoothness of $h$ is assumed.
-- source:
--   Wald, General Relativity (1984), §10.2; Poisson, A Relativist's Toolkit (2004), §3.3; source file Gravitation/AdaptedSlicing.lean of the Physlib gravity branch

import Mathlib
import Definitions.hex_72.hex_bb.Def_AdaptedSlicing

theorem GeneralRelativity.adaptedRiemann_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (a b k l : Fin 3) :
    adaptedRiemann (adaptedMetric h) ginv x
        (Fin.succ a) (Fin.succ b) (Fin.succ k) (Fin.succ l)
      = spatialRiemann h hinv x a b k l
        + extrinsicCurvatureMixed h ginv hinv x a k * extrinsicCurvature h ginv x b l
        - extrinsicCurvatureMixed h ginv hinv x a l * extrinsicCurvature h ginv x b k := by sorry
