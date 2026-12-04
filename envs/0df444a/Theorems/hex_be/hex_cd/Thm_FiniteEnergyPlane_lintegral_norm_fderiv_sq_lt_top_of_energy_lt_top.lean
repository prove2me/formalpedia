-- Prove2me | Theorems.hex_be.hex_cd.Thm_FiniteEnergyPlane_lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
-- name    : FiniteEnergyPlane.lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:30:34.843149+00:00
-- url     : https://prove2.me/theorems/becde036-ea5d-5d3d-9dad-5d9e46c0dfa2
-- title:
--   Finite Hofer energy bounds the Dirichlet energy of a pseudoholomorphic curve in a compact region
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^{2n+2}\setminus\{0\}=\mathbb{R}\times S$.
--
--   Let $U\subset\mathbb{C}$ be open and $u:U\to\mathbb{R}^{2n+2}$ be $\tilde J$-holomorphic with finite Hofer energy $E(u)<\infty$ on $U$. Assume $u(U)\subset Q$ for a compact set $Q$ with $0\notin Q$. Then
--   $$\int_U |Du|^2\,ds\,dt<\infty .$$
--
--   Role: converts Hofer's energy into the Euclidean Dirichlet energy of $u$ when the image stays in a compact part of the symplectization, so that results stated for almost complex structures on a vector space apply.
--
--   **Formalization Note** $|Du|$ is the operator norm of `fderiv ℝ u z`, and the integral is the lower Lebesgue integral of `ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)` over `U`. $E(u)$ is `energy H U u`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Finite Hofer energy controls the Dirichlet energy on compact regions. Let `u` be `J̃`-holomorphic on
an open set `U ⊆ ℂ` with finite Hofer energy there, and let `u(U)` lie in a compact set `Q` that avoids
the origin. Then `∫_U |Du|² < ∞`. -/
theorem lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (Q : Set (V n)) (hQ : IsCompact Q) (hQ₀ : (0 : V n) ∉ Q)
    (u : ℂ → V n) (hmaps : Set.MapsTo u U Q)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (hE : energy H U u < ⊤) :
    ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
  sorry

end FiniteEnergyPlane
