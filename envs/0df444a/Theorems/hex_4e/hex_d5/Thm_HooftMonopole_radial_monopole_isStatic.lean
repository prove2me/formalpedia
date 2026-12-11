-- Prove2me | Theorems.hex_4e.hex_d5.Thm_HooftMonopole_radial_monopole_isStatic
-- name    : HooftMonopole.radial_monopole_isStatic
-- status  : Open
-- author  : @steinfurt
-- created : 2026-12-11T14:37:13.794562+00:00
-- url     : https://prove2.me/theorems/4ed5728f-f278-5d9c-880e-4301a9e9f65f
-- title:
--   A radial monopole is a static solution of the full field equations
-- statement:
--   Let $(q,w)$ be a radial monopole for coupling $e$, self-coupling $\lambda$ and vacuum value $F$: the hedgehog fields are $C^\infty$ of finite energy and critical points of the reduced radial energy, with the far-field behaviour (2.14)--(2.15). Then
--   $$
--   Q_a(x)=x_a\,q(|x|),\qquad W^a_{\ i}(x)=\varepsilon_{iab}\,x_b\,w(|x|)
--   $$
--   is a **static solution of the full three-dimensional field equations** of the static $\mathrm{SO}(3)$ Georgi--Glashow model: the fields are $C^\infty$; the energy density
--   $$
--   \mathcal E=\tfrac14 G^a_{ij}G^a_{ij}+\tfrac12 D_iQ_aD_iQ_a+\tfrac18\lambda\,(Q_aQ_a-F^2)^2
--   $$
--   is integrable on $\mathbb R^3$; and the total energy $E=\int_{\mathbb R^3}\mathcal E\,d^3x$ is stationary,
--   $$
--   \left.\frac{d}{dt}\right|_{t=0}E[Q+t\,\delta Q,\,W+t\,\delta W]=0,
--   $$
--   for every pair of smooth compactly supported variations $\delta Q$ of the Higgs field and $\delta W_i$ of the spatial gauge field — not only for variations inside the spherically symmetric ansatz.
--
--   This is the passage from the reduced one-dimensional Euler--Lagrange equations to the full field equations. Evaluated on hedgehog fields the three-dimensional Euler--Lagrange expression reduces to the radial one, so the radial equations holding at every $r>0$ make the energy stationary in every field direction. It is this step that turns 't Hooft's reduced solution into a solution of the classical field equations.
--
--   **Formalization Note** The hypothesis is the predicate `IsRadialMonopole` of the imported definition `HooftMonopole_Radial`; the conclusion is `IsStaticSolution` of `HooftMonopole_Defs`.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 pp. 279-281, eqs. (2.2), (2.8), (2.9), (2.12)-(2.13)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem radial_monopole_isStatic (e lam F : ℝ) (q w : ℝ → ℝ) (h : IsRadialMonopole e lam F q w) :
    IsStaticSolution e lam F (hedgehogHiggs q) (hedgehogGauge w) := by sorry

end HooftMonopole
