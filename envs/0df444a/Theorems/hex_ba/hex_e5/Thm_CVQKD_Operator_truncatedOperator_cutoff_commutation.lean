-- Prove2me | Theorems.hex_ba.hex_e5.Thm_CVQKD_Operator_truncatedOperator_cutoff_commutation
-- name    : CVQKD.Operator.truncatedOperator_cutoff_commutation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:25.329742+00:00
-- url     : https://prove2.me/theorems/bae536c9-4992-5d81-b6a8-7396d005f8b6
-- title:
--   truncated Operator cutoff commutation (Operator.BlockAssembly)
-- statement:
--   In the `CVQKD.Operator.BlockAssembly` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.truncatedOperator_cutoff_commutation`) establishes the following result: The actual full coherent mixture commutes with the actual pair cutoff.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 9 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.truncatedOperator_cutoff_commutation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.truncatedOperator_cutoff_commutation (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη : η < 1) : truncatedOperator n η ∘L pairCutoffProjection n K = pairCutoffProjection n K ∘L truncatedOperator n η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/BlockAssembly.lean#L148-L155

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Data.Finsupp.Encodable

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.truncatedOperator_cutoff_commutation (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη : η < 1) :
    truncatedOperator n η ∘L pairCutoffProjection n K =
      pairCutoffProjection n K ∘L truncatedOperator n η := by sorry
