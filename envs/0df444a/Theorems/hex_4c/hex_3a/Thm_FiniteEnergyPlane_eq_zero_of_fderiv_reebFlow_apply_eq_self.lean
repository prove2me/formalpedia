-- Prove2me | Theorems.hex_4c.hex_3a.Thm_FiniteEnergyPlane_eq_zero_of_fderiv_reebFlow_apply_eq_self
-- name    : FiniteEnergyPlane.eq_zero_of_fderiv_reebFlow_apply_eq_self
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:34:16.341247+00:00
-- url     : https://prove2.me/theorems/4c3a1d50-aff6-5ba0-baeb-c9b8f4d07470
-- title:
--   The linearized return map of a nondegenerate Reeb orbit in terms of an ambient flow
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped with contact structure $\xi$ and Reeb field $R$, and let $P=(x,T)$ be a nondegenerate periodic Reeb orbit. Let $\Phi:\mathbb R\times\mathbb R^{2n+2}\to\mathbb R^{2n+2}$ be smooth with $\Phi_0=\mathrm{id}$, $\Phi_s\circ\Phi_t=\Phi_{s+t}$, $H\circ\Phi_t=H$, and $\frac{d}{ds}\Phi_s(y)=R(\Phi_s(y))$ for $y\in S$. Then
--   $$\Phi_\tau(x(0))=x(\tau)\quad(\tau\in\mathbb R),\qquad k\in\xi_{x(0)},\ D\Phi_{-T}(x(0))k=k\ \Longrightarrow\ k=0.$$
--
--   **Role.** Nondegeneracy is defined through the linearized equation along $P$. This statement expresses it through the spatial derivative of any ambient flow that extends the Reeb flow.
--
--   **Formalization note.** The flow is an explicit argument; such flows exist by `exists_reebFlow`. $D\Phi_{-T}$ is the full derivative in $\mathbb R^{2n+2}$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `Φ` be a smooth flow on `ℝ^{2n+2}` that preserves `H` and restricts to the Reeb flow on the strictly
star-shaped level `H = 1`, and let `P = (x, T)` be a nondegenerate periodic Reeb orbit. Then `Φ_τ(x(0)) = x(τ)`, and the
only vector of `ξ_{x(0)}` fixed by `DΦ_{-T}(x(0))` is `0`. -/
theorem eq_zero_of_fderiv_reebFlow_apply_eq_self {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t) :
    (∀ τ, Φ τ (P.x 0) = P.x τ) ∧ ∀ k : V n, IsInXi H (P.x 0) k →
      fderiv ℝ (Φ (-P.T)) (P.x 0) k = k → k = 0 := by
  sorry

end FiniteEnergyPlane
