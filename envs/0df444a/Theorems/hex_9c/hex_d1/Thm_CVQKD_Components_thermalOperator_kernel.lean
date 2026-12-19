-- Prove2me | Theorems.hex_9c.hex_d1.Thm_CVQKD_Components_thermalOperator_kernel
-- name    : CVQKD.Components.thermalOperator_kernel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:36.32815+00:00
-- url     : https://prove2.me/theorems/9cd1118d-e140-5222-a266-7cf87c42a896
-- title:
--   thermal Operator kernel (Components.OneModeThermal)
-- statement:
--   In the `CVQKD.Components.OneModeThermal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.thermalOperator_kernel`) establishes the formalized property **thermal Operator kernel** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The literal countable one-mode thermal operator in the existing occupation space, including zero ratio and convergence in the genuine trace norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.thermalOperator_kernel` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.thermalOperator_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z w : ℂ) : inner ℂ (oneModeCoherent z) (operator (thermalOperator r) (oneModeCoherent w)) = ((1 - r : ℝ) : ℂ) * Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + (r : ℂ) * conj z * w)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneModeThermal.lean#L142-L157

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
/-! The literal countable one-mode thermal operator in the existing occupation
space, including zero ratio and convergence in the genuine trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem CVQKD.Components.thermalOperator_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (thermalOperator r) (oneModeCoherent w)) =
      ((1 - r : ℝ) : ℂ) * Complex.exp
        (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + (r : ℂ) * conj z * w) := by sorry
