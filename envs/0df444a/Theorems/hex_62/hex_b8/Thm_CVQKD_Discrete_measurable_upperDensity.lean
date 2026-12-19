-- Prove2me | Theorems.hex_62.hex_b8.Thm_CVQKD_Discrete_measurable_upperDensity
-- name    : CVQKD.Discrete.measurable_upperDensity
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:34.432674+00:00
-- url     : https://prove2.me/theorems/62b80ebe-4afb-5ad6-93f1-9d7126a9fde5
-- title:
--   measurable upper Density (Discrete.Recovery.Field)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Field` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.measurable_upperDensity`) establishes the formalized property **measurable upper Density** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The continuous quadratic form and its normalization, including s = 0.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.measurable_upperDensity` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.measurable_upperDensity (s h a : ℝ) (ψ : Joint n H) (R : H →L[ℂ] H) : Measurable (upperDensity s h a ψ R)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Field.lean#L123-L129

import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The continuous quadratic form and its normalization, including s = 0. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem CVQKD.Discrete.measurable_upperDensity (s h a : ℝ) (ψ : Joint n H) (R : H →L[ℂ] H) :
    Measurable (upperDensity s h a ψ R) := by sorry
