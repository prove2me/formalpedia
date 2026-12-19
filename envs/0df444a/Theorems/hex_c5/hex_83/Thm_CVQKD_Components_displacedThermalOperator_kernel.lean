-- Prove2me | Theorems.hex_c5.hex_83.Thm_CVQKD_Components_displacedThermalOperator_kernel
-- name    : CVQKD.Components.displacedThermalOperator_kernel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:01.692479+00:00
-- url     : https://prove2.me/theorems/c583e435-438e-5d51-b6f4-a369dba5e51b
-- title:
--   displaced Thermal Operator kernel (Components.OneModeDisplacedThermal)
-- statement:
--   In the `CVQKD.Components.OneModeDisplacedThermal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.displacedThermalOperator_kernel`) establishes the formalized property **displaced Thermal Operator kernel** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The full off-diagonal kernel and eigenvectors of the constructed displaced thermal operator. Identification with the actual conditional state is separate.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.displacedThermalOperator_kernel` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.displacedThermalOperator_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m z w : ℂ) : inner ℂ (oneModeCoherent z) (operator (displacedThermalOperator r m) (oneModeCoherent w)) = displacedThermalKernel r m z w`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneModeDisplacedThermal.lean#L57-L68

import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.displacedThermalOperator_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (displacedThermalOperator r m) (oneModeCoherent w)) =
      displacedThermalKernel r m z w := by sorry
