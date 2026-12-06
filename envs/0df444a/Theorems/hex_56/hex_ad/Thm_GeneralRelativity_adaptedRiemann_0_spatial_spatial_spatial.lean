-- Prove2me | Theorems.hex_56.hex_ad.Thm_GeneralRelativity_adaptedRiemann_0_spatial_spatial_spatial
-- name    : GeneralRelativity.adaptedRiemann_0_spatial_spatial_spatial
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T20:27:12.034211+00:00
-- url     : https://prove2.me/theorems/56add6f6-6fe1-5758-8971-0cd557c54605
-- title:
--   Codazzi-Mainardi relation for a slicing
-- statement:
--   For a metric in adapted coordinates (lapse one, vanishing shift, $g_{tt}=-1$, $g_{ti}=0$, $g_{ij}=h_{ij}$, inverse $g^{tt}=-1$, $g^{ti}=0$, $g^{ij}=h^{ij}$), with extrinsic curvature $K_{ij}=-\tfrac12\partial_t h_{ij}$, the component of the four-dimensional Riemann tensor with one time index is the antisymmetrised spatial covariant derivative of $K$: $${}^{4}R_{tijk} = -\left(\nabla_j K_{ik} - \nabla_k K_{ij}\right),$$ where $\nabla_j K_{ik}=\partial_jK_{ik}-{}^{3}\Gamma^{m}_{ji}K_{mk} - {}^{3}\Gamma^{m}_{jk}K_{im}$. This is the Codazzi-Mainardi relation: the extrinsic curvature of a surface is not free, its curl is fixed by spacetime curvature. It holds wherever the coordinate derivatives exist.
-- source:
--   Wald, General Relativity (1984), §10.2; Poisson, A Relativist's Toolkit (2004), §3.3; source file Gravitation/AdaptedSlicing.lean of the Physlib gravity branch

import Mathlib
import Definitions.hex_72.hex_bb.Def_AdaptedSlicing

theorem GeneralRelativity.adaptedRiemann_0_spatial_spatial_spatial
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i j k : Fin 3) :
    adaptedRiemann (adaptedMetric h) ginv x 0 (Fin.succ i)
        (Fin.succ j) (Fin.succ k)
      = -(spatialCovDerivK h ginv hinv x j i k - spatialCovDerivK h ginv hinv x k i j) := by sorry
