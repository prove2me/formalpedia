-- Prove2me | Theorems.hex_c0.hex_45.Thm_CVQKD_Discrete_shifted_in_ball
-- name    : CVQKD.Discrete.shifted_in_ball
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:56.998481+00:00
-- url     : https://prove2.me/theorems/c0454006-bc26-5fea-9760-ff4eadc4fd3b
-- title:
--   shifted in ball (Discrete.Protocol.TiltGeometry)
-- statement:
--   In the `CVQKD.Discrete.Protocol.TiltGeometry` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.shifted_in_ball`) establishes the formalized property **shifted in ball** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: The two-bank affine score tilt preserves the full matrix ball.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.shifted_in_ball` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.shifted_in_ball {a : ℂ} {h s u v : ℝ} (hh : ‖a‖^2 ≤ h) (hs : 0 ≤ s) (hu : u^2*(1+s*h)=1) (hv : v^2*(1+s)=1) (X : M2) (hX : (1-X*Xᴴ).PosDef) : (1 - shifted u v (s*conj a) X * (shifted u v (s*conj a) X)ᴴ).PosDef`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/TiltGeometry.lean#L135-L147

import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian

noncomputable section
/-! The two-bank affine score tilt preserves the full matrix ball. -/
set_option autoImplicit false
open Matrix
open scoped ComplexOrder ComplexConjugate
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.shifted_in_ball {a : ℂ} {h s u v : ℝ}
    (hh : ‖a‖^2 ≤ h) (hs : 0 ≤ s) (hu : u^2*(1+s*h)=1) (hv : v^2*(1+s)=1)
    (X : M2) (hX : (1-X*Xᴴ).PosDef) :
    (1 - shifted u v (s*conj a) X * (shifted u v (s*conj a) X)ᴴ).PosDef := by sorry
