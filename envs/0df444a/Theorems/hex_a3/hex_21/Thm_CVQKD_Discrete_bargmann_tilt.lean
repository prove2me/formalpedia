-- Prove2me | Theorems.hex_a3.hex_21.Thm_CVQKD_Discrete_bargmann_tilt
-- name    : CVQKD.Discrete.bargmann_tilt
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:21.440482+00:00
-- url     : https://prove2.me/theorems/a3213074-d62f-5adb-80ba-18c7f4162cba
-- title:
--   bargmann tilt (Discrete.TiltedEffect)
-- statement:
--   In the `CVQKD.Discrete.TiltedEffect` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bargmann_tilt`) establishes the following result: Composition formula for every input vector, including the inverse columns.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bargmann_tilt` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bargmann_tilt {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ) (v : Mode) : bargmann z (tiltEffect d w g v) = Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d * bargmann ((z + conj w) / d) v`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/TiltedEffect.lean#L134-L150

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section
/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.bargmann_tilt {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ) (v : Mode) :
    bargmann z (tiltEffect d w g v) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) v := by sorry
