-- Prove2me | Theorems.hex_7b.hex_4a.Thm_IDPDilation_lcm_dvd_dilation
-- name    : IDPDilation.lcm_dvd_dilation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:23.907906+00:00
-- url     : https://prove2.me/theorems/7b4afde2-3da2-52f6-9a11-539e725cb353
-- title:
--   Dilation factors for the IDP are divisible by $\mathrm{lcm}(1,\dots,\Delta)$ (one-row case of Ligthart, Prop. 22)
-- statement:
--   Let $\mathcal A$ be a class of integer constraint matrices that contains, for every integer $1\le N\le\Delta$, the $1\times1$ matrix $(N)$. Suppose $\mathcal A$ has the integer decomposition property after an $M$-dilation, i.e. for every $A\in\mathcal A$ and every integral $b$ the polyhedron $M\cdot\{x\ge0: Ax=b\}$ has the IDP. Then
--
--   $$\mathrm{lcm}(1,2,\dots,\Delta)\ \text{ divides }\ M.$$
--
--   In particular $M\ge\mathrm{lcm}(1,\dots,\Delta)=2^{\Omega(\Delta)}$. So the exponential dilation factors in the IDP results for matrices with entries bounded by $\Delta$ (and the period $M$ in the periodic convexity of their value functions) cannot be avoided. The reason is that a polyhedron with the IDP is integral, while $M\cdot\{x\ge0: Nx=1\}=\{M/N\}$ is integral only if $N\mid M$.
--
--   **Formalization Note** The hypothesis only requires the $1\times1$ matrices $(N)$, $1\le N\le\Delta$, to lie in the class (for instance, the class of all matrices with entries in $\{-\Delta,\dots,\Delta\}$). $\mathrm{lcm}(1,\dots,\Delta)$ is `(Finset.Icc 1 Δ).lcm id`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 30, Proposition 22 (lower bound M ≥ 2^{Ω(Δm)} via lcm{1,…,U} | M); this is the one-row case m = 1 of its proof, with U = Δ. Uses the platform definitions IDPAfterDilation / HasIDP (Definition 4).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem lcm_dvd_dilation (cls : MatrixClass) (M Δ : ℕ)
    (hcls : ∀ N : ℕ, 1 ≤ N → N ≤ Δ → (⟨1, 1, fun _ _ => (N : ℤ)⟩ : SizedMatrix) ∈ cls)
    (h : IDPAfterDilation cls M) : (Finset.Icc 1 Δ).lcm id ∣ M := by sorry

end IDPDilation
