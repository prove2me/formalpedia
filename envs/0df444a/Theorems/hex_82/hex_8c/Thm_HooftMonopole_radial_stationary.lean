-- Prove2me | Theorems.hex_82.hex_8c.Thm_HooftMonopole_radial_stationary
-- name    : HooftMonopole.radial_stationary
-- status  : Open
-- author  : @steinfurt
-- created : 2026-12-11T20:03:56.642285+00:00
-- url     : https://prove2.me/theorems/828c03db-0c48-5ae8-b3a0-eb0675d823df
-- title:
--   The reduced Euler--Lagrange equations give stationarity of the full energy
-- statement:
--   Let $(q,w)$ be a radial monopole for couplings $e,\lambda,F$: the hedgehog fields are $C^\infty$ of finite radius-energy, and $(q,w)$ is a critical point of the reduced radial energy
--   $$
--   E_{\mathrm{rad}}[q,w]=4\pi\int_0^\infty r^2\,\mathcal E_{\mathrm{rad}}(r)\,dr
--   $$
--   under every smooth compactly supported variation of the profiles supported in $r>0$. Then the full static energy
--   $$
--   E[Q,W]=\int_{\mathbb R^3}\Big(\tfrac14G^a_{ij}G^a_{ij}+\tfrac12D_iQ_aD_iQ_a+\tfrac18\lambda(Q_aQ_a-F^2)^2\Big)dx
--   $$
--   is stationary at the hedgehog configuration under **every** smooth compactly supported variation of the Higgs field and of the spatial gauge field:
--   $$
--   \left.\frac{d}{dt}\right|_{t=0}E\big[Q+t\,\delta Q,\;W+t\,\delta W\big]=0,
--   $$
--   not only along variations inside the ansatz.
--
--   This is 't Hooft's passage from the reduced equations (2.12)--(2.13) to the field equations. The three-dimensional Euler--Lagrange expression of $E$, evaluated on hedgehog fields, reduces to the radial one, so criticality of the reduced functional at every $r>0$ makes the energy stationary in every field direction. It is what turns the solution of the one-dimensional problem into a solution of the classical field equations.
--
--   **Formalization Note** The hypothesis is the predicate `IsRadialMonopole` of `HooftMonopole_Radial`, with its criticality clause quantified over smooth compactly supported profile variations whose support lies in `Set.Ioi 0`; the conclusion is the last conjunct of `IsStaticSolution`.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 pp. 279-281, eqs. (2.1)-(2.3), (2.9), (2.12)-(2.13)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem radial_stationary (e lam F : ℝ) (q w : ℝ → ℝ) (h : IsRadialMonopole e lam F q w) :
    ∀ (δQ : Space → Space) (δW : Fin 3 → Space → Space),
      ContDiff ℝ (⊤ : ℕ∞) δQ → HasCompactSupport δQ →
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (δW i)) → (∀ i, HasCompactSupport (δW i)) →
      HasDerivAt
        (fun t : ℝ => energy e lam F (fun x => hedgehogHiggs q x + t • δQ x)
          (fun i x => hedgehogGauge w i x + t • δW i x))
        0 0 := by sorry

end HooftMonopole
