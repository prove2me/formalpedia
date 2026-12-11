-- Prove2me | Theorems.hex_b4.hex_3e.Thm_HooftMonopole_radial_monopole_far_field
-- name    : HooftMonopole.radial_monopole_far_field
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T15:24:47.382923+00:00
-- url     : https://prove2.me/theorems/b43eb003-f8ae-5502-af93-6f68a9c6be20
-- title:
--   The far field of a radial monopole is the field of a magnetic charge $4\pi/e$
-- statement:
--   Let $e>0$, $\lambda>0$, $F>0$, and let $(q,w)$ be a radial monopole for these parameters: the hedgehog fields $Q_a(x)=x_aq(|x|)$, $W^a_{\ i}(x)=\varepsilon_{iab}x_bw(|x|)$ are smooth of finite energy, $(q,w)$ is critical for the reduced radial energy, and at infinity $q(r)=F/r+O(e^{-\kappa r})$, $w(r)=-1/(er^2)+O(e^{-\kappa r})$ together with the analogous bounds on $q'$ and $w'$.
--
--   Then the configuration has the far field of a magnetic monopole:
--   $$
--   Q_a(x)-F\,\frac{x_a}{|x|}\longrightarrow 0,
--   \qquad
--   |x|^2F_{ij}(x)+\frac{1}{e}\,\varepsilon_{ija}\,\frac{x_a}{|x|}\longrightarrow 0
--   \qquad (|x|\to\infty),
--   $$
--   where $F_{ij}$ is the gauge-invariant electromagnetic tensor (2.17). Equivalently, the magnetic flux through large spheres tends to $4\pi/e$ in magnitude.
--
--   These are 't Hooft's eqs. (2.20)--(2.21). The sign of the leading term is fixed by the normalisation $\sqrt{Q_aQ_a}=q(|x|)|x|$, which is why $F>0$ (the physically relevant sign of the vacuum value) is part of the hypotheses: for $F<0$ the mirror configuration carries the opposite field. The statement combines the decay of the Higgs profile to the radial isovector with the exact identity that the electromagnetic tensor of any unit-radial hedgehog is the Dirac monopole field.
--
--   **Formalization Note** The conclusion is stated with respect to the cocompact filter on $\mathbb R^3$; `IsRadialMonopole`, `hedgehogHiggs`, `hedgehogGauge` come from `HooftMonopole_Radial` and `HooftMonopole_Defs`.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 p. 281, eqs. (2.14)-(2.15), (2.17), (2.20)-(2.21)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem radial_monopole_far_field (e lam F : ℝ) (he : 0 < e) (hF : 0 < F) (q w : ℝ → ℝ)
    (h : IsRadialMonopole e lam F q w) :
    Tendsto (fun x : Space => hedgehogHiggs q x - (F / ‖x‖) • x) (cocompact Space) (𝓝 0) ∧
      ∀ i j : Fin 3,
        Tendsto (fun x : Space => ‖x‖ ^ 2 * emField e (hedgehogHiggs q) (hedgehogGauge w) i j x
            + (1 / e) * ∑ a, levi i j a * (x a / ‖x‖)) (cocompact Space) (𝓝 0) := by sorry

end HooftMonopole
