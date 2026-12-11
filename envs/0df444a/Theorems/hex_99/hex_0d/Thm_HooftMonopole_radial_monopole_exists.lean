-- Prove2me | Theorems.hex_99.hex_0d.Thm_HooftMonopole_radial_monopole_exists
-- name    : HooftMonopole.radial_monopole_exists
-- status  : Open
-- author  : @steinfurt
-- created : 2026-12-11T14:37:13.965994+00:00
-- url     : https://prove2.me/theorems/990ded6f-cb59-5727-838b-93d3120d1e20
-- title:
--   Existence of the radial monopole profiles ('t Hooft's reduced boundary-value problem)
-- statement:
--   For every gauge coupling $e>0$, Higgs self-coupling $\lambda>0$ and vacuum expectation value $F>0$ there exist radial profiles $q,w:\mathbb R\to\mathbb R$ such that the hedgehog configuration (2.8),
--   $$
--   Q_a(x)=x_a\,q(|x|),\qquad W^a_{\ i}(x)=\varepsilon_{iab}\,x_b\,w(|x|),
--   $$
--   is a radial monopole: the fields are $C^\infty$ on $\mathbb R^3$; the radial energy density $r\mapsto r^2\mathcal E_{\mathrm{rad}}(r)$ of eq. (2.9) is integrable on $(0,\infty)$; the reduced energy functional
--   $$
--   E_{\mathrm{rad}}[q,w]=4\pi\int_0^\infty r^2\,\mathcal E_{\mathrm{rad}}(r)\,dr
--   $$
--   has vanishing first variation at $(q,w)$ in every smooth compactly supported profile direction supported away from the origin; and for some $\kappa>0$
--   $$
--   q(r)=\frac{F}{r}+O(e^{-\kappa r}),\qquad q'(r)=-\frac{F}{r^2}+O(e^{-\kappa r}),\qquad
--   w(r)=-\frac{1}{e\,r^2}+O(e^{-\kappa r}),\qquad w'(r)=\frac{2}{e\,r^3}+O(e^{-\kappa r}).
--   $$
--
--   This is the existence half of 't Hooft's Sect. 2. The reduced problem is the nonlinear second-order system (2.12)--(2.13) with regularity at $r=0$ and the boundary conditions (2.6) and (2.14)--(2.15) at infinity; 't Hooft obtains its solution by numerical minimisation of the energy over trial functions, so a proof must supply an existence theorem for the coupled boundary-value problem together with the exponential decay of the corrections to the power laws at infinity.
--
--   **Formalization Note** The statement is phrased through the predicate `IsRadialMonopole` of the imported definition `HooftMonopole_Radial`, which bundles smoothness of the hedgehog fields, integrability of the radial energy density, criticality of the reduced functional, and the exponentially small deviation from the asymptotic power laws.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 pp. 279-281, eqs. (2.6), (2.8), (2.9), (2.12)-(2.15)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem radial_monopole_exists (e lam F : ℝ) (he : 0 < e) (hlam : 0 < lam) (hF : 0 < F) :
    ∃ q w : ℝ → ℝ, IsRadialMonopole e lam F q w := by sorry

end HooftMonopole
