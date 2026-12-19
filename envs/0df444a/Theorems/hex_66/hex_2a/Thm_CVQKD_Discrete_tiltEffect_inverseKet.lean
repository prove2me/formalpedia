-- Prove2me | Theorems.hex_66.hex_2a.Thm_CVQKD_Discrete_tiltEffect_inverseKet
-- name    : CVQKD.Discrete.tiltEffect_inverseKet
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:44.573981+00:00
-- url     : https://prove2.me/theorems/662af4f6-b804-5f46-babf-80e3faa21435
-- title:
--   tilt Effect inverse Ket (Discrete.InverseColumns)
-- statement:
--   In the `CVQKD.Discrete.InverseColumns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tiltEffect_inverseKet`) establishes the following result: Domain and exact action of the full inverse, one number ket at a time.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 5 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tiltEffect_inverseKet` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tiltEffect_inverseKet {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (j : ℕ) : tiltEffect d w g (inverseKet d w g j) = oneModeBasis j`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseColumns.lean#L51-L63

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.tiltEffect_inverseKet {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (j : ℕ) :
    tiltEffect d w g (inverseKet d w g j) = oneModeBasis j := by sorry
