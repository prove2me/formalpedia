-- Prove2me | Theorems.hex_54.hex_61.Thm_CVQKD_Components_squeezedThermalOperator_kernel
-- name    : CVQKD.Components.squeezedThermalOperator_kernel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:08.847764+00:00
-- url     : https://prove2.me/theorems/5461996d-1111-57a5-bc36-5950dc404b38
-- title:
--   squeezed Thermal Operator kernel (Components.SqueezedThermal)
-- statement:
--   In the `CVQKD.Components.SqueezedThermal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.squeezedThermalOperator_kernel`) establishes the following result: Exact full off-diagonal kernel of the actual constructed sandwich.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.squeezedThermalOperator_kernel` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.squeezedThermalOperator_kernel {r₁ r₂ : ℝ} (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) : inner ℂ (twoModeCoherent u) (operator (squeezedThermalOperator r₁ r₂ z hz) (twoModeCoherent v)) = squeezedThermalKernel r₁ r₂ z u v`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezedThermal.lean#L194-L224

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The full off-diagonal kernel of the constructed squeezed thermal operator.
The single Gaussian composition is an identity of actual bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.squeezedThermalOperator_kernel {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (operator (squeezedThermalOperator r₁ r₂ z hz) (twoModeCoherent v)) =
      squeezedThermalKernel r₁ r₂ z u v := by sorry
