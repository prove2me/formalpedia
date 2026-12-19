-- Prove2me | Theorems.hex_62.hex_86.Thm_CVQKD_Discrete_tiltEffect_positive
-- name    : CVQKD.Discrete.tiltEffect_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:33.283553+00:00
-- url     : https://prove2.me/theorems/628689c3-8aa0-58f7-9371-3d9aef7946e2
-- title:
--   tilt Effect positive (Discrete.TiltedEffect)
-- statement:
--   In the `CVQKD.Discrete.TiltedEffect` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tiltEffect_positive`) establishes the formalized property **tilt Effect positive** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The continuous heterodyne integral and its action on the full one-mode space. The weight includes the heterodyne factor 1/π.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tiltEffect_positive` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tiltEffect_positive {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) : (tiltEffect d w g).IsPositive`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/TiltedEffect.lean#L74-L81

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

theorem CVQKD.Discrete.tiltEffect_positive {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltEffect d w g).IsPositive := by sorry
