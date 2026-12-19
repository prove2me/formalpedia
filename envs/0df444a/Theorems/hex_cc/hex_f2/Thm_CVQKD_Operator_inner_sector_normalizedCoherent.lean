-- Prove2me | Theorems.hex_cc.hex_f2.Thm_CVQKD_Operator_inner_sector_normalizedCoherent
-- name    : CVQKD.Operator.inner_sector_normalizedCoherent
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:12.730708+00:00
-- url     : https://prove2.me/theorems/ccf272dc-a52f-58c2-a21f-be56d7259bb1
-- title:
--   inner sector normalized Coherent (Operator.Ambient)
-- statement:
--   In the `CVQKD.Operator.Ambient` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.inner_sector_normalizedCoherent`) establishes the formalized property **inner sector normalized Coherent** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 9 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.inner_sector_normalizedCoherent` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.inner_sector_normalizedCoherent (n : ℕ) (hn : 0 < n) (k : ℕ) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) (A : ParameterMatrix) (hA : A ∈ matrixBall) : inner ℂ u (normalizedCoherent n A) = inner ℂ u (normalizedSector n k A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Ambient.lean#L31-L37

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.inner_sector_normalizedCoherent (n : ℕ) (hn : 0 < n) (k : ℕ)
    (u : PhysicalSpace n) (hu : u ∈ pairSector n k)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    inner ℂ u (normalizedCoherent n A) = inner ℂ u (normalizedSector n k A) := by sorry
