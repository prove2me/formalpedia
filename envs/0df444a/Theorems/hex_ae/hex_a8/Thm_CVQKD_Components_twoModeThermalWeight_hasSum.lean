-- Prove2me | Theorems.hex_ae.hex_a8.Thm_CVQKD_Components_twoModeThermalWeight_hasSum
-- name    : CVQKD.Components.twoModeThermalWeight_hasSum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:20.848433+00:00
-- url     : https://prove2.me/theorems/aea8d8c6-8886-56bb-afa5-9817554cf0f8
-- title:
--   two Mode Thermal Weight has Sum (Components.TwoModeThermal)
-- statement:
--   In the `CVQKD.Components.TwoModeThermal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.twoModeThermalWeight_hasSum`) establishes the formalized property **two Mode Thermal Weight has Sum** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The literal full two-mode thermal diagonal and its coherent-vector action. All series converge in the existing genuine trace norm, including zero ratios.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.twoModeThermalWeight_hasSum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.twoModeThermalWeight_hasSum {r₁ r₂ : ℝ} (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) : HasSum (twoModeThermalWeight r₁ r₂) 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/TwoModeThermal.lean#L27-L36

import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal

noncomputable section
/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem CVQKD.Components.twoModeThermalWeight_hasSum {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    HasSum (twoModeThermalWeight r₁ r₂) 1 := by sorry
