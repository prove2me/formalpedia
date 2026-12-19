-- Prove2me | Theorems.hex_59.hex_d6.Thm_CVQKD_Discrete_inverseLift_compression
-- name    : CVQKD.Discrete.inverseLift_compression
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:13.612049+00:00
-- url     : https://prove2.me/theorems/59d6a487-7c20-5657-8f43-cfc77193036e
-- title:
--   inverse Lift compression (Discrete.InverseCompression)
-- statement:
--   In the `CVQKD.Discrete.InverseCompression` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.inverseLift_compression`) establishes the formalized property **inverse Lift compression** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Exact compression of the full inverse to an arbitrary number cutoff. The inverse is only specified on the range of the number embedding.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.inverseLift_compression` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.inverseLift_compression (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) : (numberExtract m).comp (inverseLift m d w g) = (Real.exp g : ℂ) • (inverseFactor m d w).comp (adjoint (inverseFactor m d w))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseCompression.lean#L102-L111

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Exact compression of the full inverse to an arbitrary number cutoff.
The inverse is only specified on the range of the number embedding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem CVQKD.Discrete.inverseLift_compression (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (numberExtract m).comp (inverseLift m d w g) =
      (Real.exp g : ℂ) • (inverseFactor m d w).comp (adjoint (inverseFactor m d w)) := by sorry
